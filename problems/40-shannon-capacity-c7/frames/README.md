# A sharp limit for a paired construction on the seven-cycle

The [paper](main.pdf) proves a restricted optimum for a ten-coordinate construction with three independently placed inputs. Each input ranges over the 3,136,589,568 isometric copies and completions of a 357-word core. There are two equality classes at eight active pairs and 322 neutral words. Even when each active end edge gets its own auxiliary code, the maximum size is 134,753. Among these maximizers the outside count used in the recursive construction is at most 27,512, with equality possible. This does not establish the unrestricted independence number in length ten.

Use Python 3.11 or newer and a C++20 compiler. From the problem directory, or from `anc` in the extracted [source archive](arxiv.tar.gz), run

~~~sh
python3 -IB frames/check.py
python3 -IB frames/strips.py
python3 -IB frames/outside.py
c++ -std=c++20 -O3 frames/audit.cpp -o check-frames
./check-frames data/bpz_seed.json
python3 -IB frames/table.py
~~~

The Python checks reconstruct the 40 relative maps, the strip compatibility test and both objectives. Run them in the displayed order. The C++ check reads only the 367 words in X from the data file and uses the printed transversals for the second objective. It enumerates the colorings and auxiliary completions directly, without reducing by symmetry. The final command checks the orbit representatives against the input and compares the resulting TeX macros byte for byte with the paper. To regenerate them explicitly, pass `--write`. Build the paper from this directory in the repository with `python3 -IB ../package.py frames`, or run `pdflatex main.tex` three times at the archive root.

The input is LVfa's JSON transcription of Pjotr Buys, Sven Polak and Jeroen Zuiddam's [base data](https://github.com/spectra-research/shannon-capacity-lean/blob/aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65/ShannonBounds/BaseC7Data.lean). Its original source and change notices are in the file. The archive includes its Apache-2.0 license. The relative alignment search, proofs and programs were developed with AI assistance. Attribution for the earlier ten-coordinate construction and related searches appears in the paper.
