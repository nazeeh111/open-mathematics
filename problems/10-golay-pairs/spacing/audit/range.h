#pragma once
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#ifdef SIX
constexpr int FirstSpacing=6, LastSpacing=6, MaxSpan=27, CAP=29;
#else
constexpr int FirstSpacing=7, LastSpacing=20, MaxSpan=23, CAP=25;
#endif
