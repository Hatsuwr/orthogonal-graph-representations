"""Enumerate both color budgets for the four-vertex path."""
from itertools import product
from fractions import Fraction as F
assert __debug__
v=(3,1,1,3)
def top(d,k):
    vals=[]
    for t in product(range(d),repeat=4):
        if any(t[j]==t[j+1] for j in range(3)):continue
        vals.append(F(sum(w for a,w in zip(t,v) if a<k),sum(v)))
    return max(vals,default=None)
assert top(1,1) is None
assert [top(2,j) for j in range(3)]==[0,F(1,2),1]
assert [top(4,j) for j in range(5)]==[0,F(3,4),1,1,1]
print('Rank-one tails, free dimension and rank cap two:',1-top(4,1),1-top(2,1))
