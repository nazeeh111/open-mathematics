# Three equal consecutive bits in every avoiding factor of length 50

Every binary word of length 50 avoiding the two-fragment formula has
a factor 000 or 111. This is sharp. The word

    0010011001011001100110101001001100101100110110100

has length 49, avoids the formula, and has no three equal consecutive
bits. Thus length 50 is the least local window size that forces a run
of three anywhere in a binary avoiding word.

To reproduce from the problem folder:

```sh
c++ -std=c++17 -O3 obstruction/search.cpp -o tripletree
./tripletree 50 50 --no-triples | diff - repetition/triple-cutoff.txt
python3 obstruction/verify.py 0010011001011001100110101001001100101100110110100
```

The enumeration fixes the first bit to 0 by complement symmetry. It
explores both extensions of every word, rejects a new triple at the
right edge and checks both possible orientations of a newly completed
formula occurrence. Every rejected occurrence uses the same four images.
The [counts](triple-cutoff.txt) give two surviving words up to complement
at length 49 and none at length 50.
