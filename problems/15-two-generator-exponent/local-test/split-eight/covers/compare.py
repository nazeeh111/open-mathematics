"""Check whether the two independently generated finite sample spans agree."""
from test import search
from local_substitution import run
def rem(x,b):
    while x and x.bit_length() in b:x^=b[x.bit_length()]
    return x
first,t=search();second,u=run();assert t==u
print('basis sizes',len(first),len(second),'containments',
      all(not rem(x,first) for x in second.values()), all(not rem(x,second) for x in first.values()),
      'target outside',bool(rem(t,first)),bool(rem(t,second)))
