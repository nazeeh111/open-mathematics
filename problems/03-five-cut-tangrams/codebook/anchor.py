"""Determine which source symbol each aligned window recovers."""
import argparse
from itertools import permutations
from pathlib import Path


def anchors(words, width):
    block_size = len(words[0])
    phases = {}
    choices = []
    for offset in range(block_size):
        candidates = [0, 1] if offset + width > block_size else [0]
        labels = {side: {} for side in candidates}
        for left, right in permutations(range(len(words)), 2):
            key = (words[left] + words[right])[offset:offset + width]
            if phases.setdefault(key, offset) != offset:
                return None
            for side in candidates.copy():
                source_letter = (left, right)[side]
                if labels[side].setdefault(key, source_letter) != source_letter:
                    candidates.remove(side)
            if not candidates:
                return None
        choices.append(candidates[0])
    return choices


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('codebook', type=Path)
    args = parser.parse_args()
    words = args.codebook.read_text().splitlines()
    profiles = {11: (19, 250), 17: (19, 250), 20: (22, 248)}
    if len(words) not in profiles or len(set(words)) != len(words):
        raise SystemExit('Expected a certified codebook of 11, 17 or 20 distinct words')
    if any(len(w) != 256 or set(w) - set('01234') for w in words):
        raise SystemExit('Every codeword must have 256 letters on alphabet 01234')
    width, switch = profiles[len(words)]
    if anchors(words, width) != [int(i >= switch) for i in range(256)]:
        raise SystemExit('Window decoding failed')
    print(f'{len(words)} codewords, length 256, window {width}, '
          f'second block at offsets {switch} through 255')


if __name__ == '__main__':
    main()
