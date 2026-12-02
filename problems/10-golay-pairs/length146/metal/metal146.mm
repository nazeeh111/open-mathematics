#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
constexpr Word universe = 34092088321ull;
struct Result {
  std::uint32_t dimension;
  std::uint32_t candidates;
};

static Word number(const char *text) {
  std::string input(text);
  std::size_t consumed;
  Word value = std::stoull(input, &consumed);
  if (consumed != input.size() || input.front() == '-')
    throw std::invalid_argument(input);
  return value;
}

int main(int argc, char **argv) {
  @autoreleasepool {
    try {
      if (argc != 8)
        throw std::invalid_argument("metal146 shader table begin end "
                                    "shard_size batch_size max_dimension");
      Word begin = number(argv[3]), end = number(argv[4]),
           shard = number(argv[5]), batch = number(argv[6]);
      Word threshold = number(argv[7]);
      uint32_t maxDim = threshold;
      if (end > universe || begin > end || !shard || !batch ||
          batch > (1u << 22) || threshold > 10)
        throw std::invalid_argument("invalid bounds or threshold");
      auto device = MTLCreateSystemDefaultDevice();
      if (!device)
        throw std::runtime_error("no Metal device");
      NSError *error = nil;
      auto code = [NSString
          stringWithContentsOfFile:[NSString stringWithUTF8String:argv[1]]
                          encoding:NSUTF8StringEncoding
                             error:&error];
      if (!code)
        throw std::runtime_error(error.localizedDescription.UTF8String);
      auto library = [device newLibraryWithSource:code
                                          options:nil
                                            error:&error];
      if (!library)
        throw std::runtime_error(error.localizedDescription.UTF8String);
      auto pipeline = [device
          newComputePipelineStateWithFunction:[library
                                                  newFunctionWithName:@"fold"]
                                        error:&error];
      if (!pipeline)
        throw std::runtime_error(error.localizedDescription.UTF8String);
      auto queue = [device newCommandQueue];
      std::array<Word, 4 * 511 * 4> table{};
      std::ifstream input(argv[2]);
      for (size_t j = 0; j < table.size(); j += 4) {
        if (!(input >> std::hex >> table[j + 1] >> table[j] >> table[j + 3] >>
              table[j + 2]) ||
            table[j + 1] >= 512 || table[j + 3] >= 512)
          throw std::runtime_error("invalid CRT table");
      }
      std::string extra;
      if (input >> extra)
        throw std::runtime_error("extra CRT data");
      auto data = [device newBufferWithBytes:table.data()
                                      length:sizeof(table)
                                     options:MTLResourceStorageModeShared];
      auto results = [device newBufferWithLength:batch * sizeof(Result)
                                         options:MTLResourceStorageModeShared];
      if (!data || !results || !queue)
        throw std::runtime_error("Metal resource allocation failed");
      for (Word start = begin; start < end;) {
        Word stop = start + std::min(shard, end - start), rejected = 0,
             lifted = 0;
        std::array<Word, 37> dims{};
        double seconds = 0;
        std::cout << "range " << start << " " << stop << "\n";
        for (Word base = start; base < stop;) {
          @autoreleasepool {
            Word n = std::min(batch, stop - base);
            auto ptr = static_cast<Result *>(results.contents);
            std::fill_n(ptr, n, Result{~uint32_t(0), ~uint32_t(0)});
            auto command = [queue commandBuffer];
            auto encoder = [command computeCommandEncoder];
            [encoder setComputePipelineState:pipeline];
            [encoder setBuffer:data offset:0 atIndex:0];
            [encoder setBytes:&base length:sizeof(base) atIndex:1];
            [encoder setBuffer:results offset:0 atIndex:2];
            [encoder setBytes:&maxDim length:sizeof(maxDim) atIndex:3];
            [encoder dispatchThreads:MTLSizeMake(n, 1, 1)
                threadsPerThreadgroup:MTLSizeMake(pipeline.threadExecutionWidth,
                                                  1, 1)];
            [encoder endEncoding];
            [command commit];
            [command waitUntilCompleted];
            if (command.status != MTLCommandBufferStatusCompleted)
              throw std::runtime_error(
                  command.error.localizedDescription.UTF8String);
            seconds += command.GPUEndTime - command.GPUStartTime;
            for (Word i = 0; i < n; i++) {
              auto [d, h] = ptr[i];
              if (d >= 64 && d <= 100 && h == 0) {
                ++rejected;
                continue;
              }
              if (d > 36 || (d > maxDim ? h != ~uint32_t(0) : h > (1u << d)))
                throw std::runtime_error("invalid device record");
              ++dims[d];
              lifted += Word(1) << d;
              if (h)
                std::cout << (d > maxDim ? "fallback " : "candidate ")
                          << base + i << " " << d << " " << h << "\n";
            }
            base += n;
          }
        }
        for (unsigned d = 0; d <= 36; d++)
          if (dims[d])
            std::cout << "dimension " << d << " " << dims[d] << "\n";
        std::cout << "summary " << rejected << " " << lifted << " " << seconds
                  << "\n"
                  << std::flush;
        start = stop;
      }
      return 0;
    } catch (const std::exception &e) {
      std::cerr << e.what() << "\n";
      return 1;
    }
  }
}
