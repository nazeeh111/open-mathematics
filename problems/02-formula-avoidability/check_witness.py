#!/usr/bin/env python3
"""Check the exact 49-symbol witness independently of the cube tree."""

WORD = "0010011001011001100110101001001100101100110110100"


def occurrences(word):
    """All feasible first positions and lengths, including overlapping copies."""
    n = len(word)
    tested = 0
    left_hits = 0
    witnesses = []
    for i in range(n):
        for a in range(1, (n-i-5)//2+1):
            for b in range(1, n-i-2*a-4+1):
                for c in range(1, (n-i-2*a-b-2)//2+1):
                    for d in range(1, (n-i-2*a-b-2*c)//2+1):
                        tested += 1
                        A = word[i:i+a]
                        B = word[i+a:i+a+b]
                        C = word[i+a+b:i+a+b+c]
                        D = word[i+a+b+c:i+a+b+c+d]
                        M = C+D+A+D+C
                        if word.startswith(A+B+M,i):
                            left_hits += 1
                            j = word.find(M+B+A)
                            if j >= 0:
                                witnesses.append((i,j,A,B,C,D))
    return tested, left_hits, witnesses


def main():
    if len(WORD) != 49 or '000' in WORD or '111' in WORD:
        raise ValueError("invalid displayed witness")
    steps, left, both = occurrences(WORD)
    if (steps,left,both) != (225170,890,[]):
        raise ValueError((steps,left,both))
    if not (WORD+'0').endswith('000'):
        raise ValueError("zero extension should contain a triple")
    if (37,40,"1","00","1","10") not in occurrences(WORD+'1')[2]:
        raise ValueError("missing shared occurrence after the one extension")
    if (0,0,"0","1","0","1") not in occurrences("0101010")[2]:
        raise ValueError("missing coincident occurrence")
    print(f"{steps} tested, {left} first fragments, no shared occurrence.")
    print("Both one-symbol extensions and the coincident control passed.")


if __name__ == "__main__":
    main()
