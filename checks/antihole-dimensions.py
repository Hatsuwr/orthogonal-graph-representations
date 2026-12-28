"""The antihole check enumerates all 174,714 proper support patterns on cycles of orders 7, 9, 11, 13, 15 and 17. It tests the path decomposition at minimum dimension, placement of the two triples and the exact four-cycle obstruction."""
import math
import random
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from math import comb as C, exp, log, sin, cos, sinh, cosh, pi, sqrt

if not __debug__:
    raise RuntimeError("Enable Python assertions")

def anti():
    count=0
    for l in range(3,9):
        h=2*l+1
        for mask in range(1<<h):
            if mask==(1<<h)-1:continue # full cycle has rank at least h-2
            missing=[i for i in range(h) if not (mask>>i)&1]
            sizes=[j-i for i,j in zip(missing,missing[1:]+[missing[0]+h])]
            lb=sum(max(1,x-1) for x in sizes)
            assert lb>=l+1
            if lb==l+1:assert sorted(sizes) in [[1]+[2]*l,[2]*(l-1)+[3]]
            count+=1
        # Two triples plus collinear pairs and a final singleton.
        groups=[0,0,0,1,1,1]+[2+j//2 for j in range(h-6)]
        assert max(groups)+1==l
        for i,j in combinations(range(h),2):
            if groups[i]==groups[j] and j-i>1:assert (i,j) in [(0,2),(3,5)]
    v=[(5,0),(4,3),(3,4),(0,5)]
    mis=[(1-F(sum(x*y for x,y in zip(v[i],v[(i+1)%4])),25)**2)/2 for i in range(4)]
    assert mis[-1]-sum(mis[:-1])==F(63,625)
    print('11. Proper cycle supports at orders 7 to 17 =',count,'four-cycle gap =',mis[-1]-sum(mis[:-1]))

if __name__ == "__main__":
    anti()
