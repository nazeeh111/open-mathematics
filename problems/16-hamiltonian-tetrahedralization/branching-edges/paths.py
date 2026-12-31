"""Cell words in the local replacement. Lower and upper case differ."""
from coordinates import INSIDE, OUTER, SPOKES, SPLITS, STEPS, corners

PASSAGES = (
    'abcd',
    'abdp bcdp',
    'abdi adip bdip bcdp',
    'abdi adip bdip bdjp cdjp bcdj',
    'abdi adip adAp aiAp biAp bdip bdjp cdjp bcdj',
    'abdi adip adlp dlAp alAp aiAp biAp bdip bdjp cdjp bcdj',
    'abdi bdip adip adlp dlAp alAp aiAp iABp biBp bjBp cjBp cdjp bdjp bcdj',
    'abdi bdip adip adlp dlAp alAp aiAp iABp biBp bjBp jBCp cjCp cdCp cdjp bdjp bcdj',
    'abdi bdip adip adlp dlAp alAp aiAp iABp biBp bjBp jBCp cjCp ckCp dkCp cdkp cdjp bdjp bcdj',
    'abdi bdip biBp iABp aiAp adip adlp alAp lADp dlDp dkDp kCDp ckCp cdkp cdjp cjCp jBCp bjBp bdjp bcdj',
)


def paths():
    answers = [s.split() for s in PASSAGES]
    for j in range(4):
        C = answers[-1][:]
        a, b = (SPOKES[k] for k in corners(j))
        i = INSIDE[j]
        k, = [k for k, c in enumerate(C) if set(c) == set('p'+a+b+i)]
        if a not in C[k-1]:
            a, b = b, a
        assert a in C[k-1] and b in C[k+1]
        C[k:k+1] = [i+x+SPLITS[j]+'p' for x in (a, b)]
        answers.append(C)
    assert len(answers) == len(STEPS)+1
    return answers


def key(t):
    return tuple(sorted(t))


def lift(F, words):
    return [key(F[v] for v in word) for word in words]
