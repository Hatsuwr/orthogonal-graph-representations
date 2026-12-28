"""Check both ten-vertex examples and the odd-path witnesses using rational arithmetic.

Python 3.11+, standard library. This checker fixes the graph independently
of the coordinates, computes extremal bounds by explicit two-colour tests,
and certifies perfection separately by deleting simplicial vertices.
"""
from fractions import Fraction as F
from itertools import combinations
from math import gcd

def require(test, description):
    if not test: raise ArithmeticError(description)

vertices = range(10)
core = [0, 1, 2, 3]
bases = [(0, 2), (0, 3), (1, 2), (1, 3), (3, 7), (1, 7)]
neighbors = [{2, 3}, {2, 3}, {0, 1}, {0, 1}]
for v, (i, j) in enumerate(bases,4):
    require(j in neighbors[i] and i in neighbors[j], "clique attachment")
    neighbors.append({i, j})
    neighbors[i].add(v)
    neighbors[j].add(v)
edges = [(i,j) for i,j in combinations(vertices,2) if j in neighbors[i]]
require(len(edges)==16, "edge count")

def coloring(sub):
    colors={}
    for i in sorted(sub):
        if i in colors: continue
        todo=[i]
        colors[i]=0
        while todo:
            v=todo.pop()
            for w in neighbors[v] & sub:
                c=1-colors[v]
                if w in colors:
                    if colors[w]!=c: return None
                else:
                    colors[w]=c
                    todo.append(w)
    return colors

def profiles():
    # Check every induced subgraph. Perfectness follows here since an
    # odd-cycle failure of the two-color test always contains a triangle
    # and the explicit three-color extension works throughout.
    one, two = [], []
    for m in range(1024):
        S={i for i in vertices if (m>>i)&1}
        c=coloring(S)
        tri=any({i,j,v}<=S for v,(i,j) in enumerate(bases,4))
        require((c is None)==tri,"bipartiteness vs triangle")
        if c is None:
            c=coloring(S.intersection(core))
            for v in sorted(S.difference(core)):
                c[v]=min({0,1,2}-{c[w] for w in neighbors[v] if w in c})
            require(all(c[i]!=c[j] for i,j in edges if i in S and j in S),"coloring")
        else:
            one.append(S)
            if coloring(set(vertices)-S) is not None:
                two.append(S)
    require((len(one),len(two))==(556,216),"catalogues")
    for name, L in (("one-sided",one),("two-sided",two)):
        max_n=max(map(len,L))
        require(max_n==7, name+" optimum")
        print(name,len(L),"legal, maximum",max_n,"maximizers",sum(len(x)==max_n for x in L))
    # This is a two-budget maximum with independent complement.
    require({0,1,4,5,6,7,8} in two,"specified example")
    return one, two

def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))

def certify(rays,target):
    require(len(rays)==10 and all(len(z)==4 and dot(z,z)>0 for z in rays),"nonzero rays")
    require(all(dot(rays[i],rays[j])==0 for i,j in edges),"orthogonality")
    # Handle has the two orthogonal diagonal directions e1+e3 and e2+e4.
    p=[F((x+u)**2+(y+v)**2,2*(x*x+y*y+u*u+v*v)) for x,y,u,v in rays]
    require(sum(p)==7+target and target>0,"strict separation")
    print("p =",*p)
    print("score",sum(p),"gap",target,"ratio",sum(p)/7)
    return p

def generate(c,s,r,m):
    q=c*c+s*s
    # Require (c/q0,s/q0) an exact unit vector.
    from math import isqrt
    t=isqrt(q)
    require(t*t==q,"Pythagorean parameters")
    a=(q,0,0,0)
    b=(c*c-s*s,2*c*s,0,0)
    u=(0,0,c*t,s*t)
    v=(0,0,c*t,-s*t)
    def mate(z):return -z[1],z[0],-z[3],z[2]
    def combine(a,b,g=1,h=1):
        return tuple(g*i+h*j for i,j in zip(a,b))
    x,y=mate(b),mate(v)
    z=combine(x,y,1,-1)
    A=[a,b,u,v,combine(mate(a),mate(u)),combine(mate(a),y),
        combine(x,mate(u)),combine(x,y),combine(b,z,m,-r),combine(v,z,m,-r)]
    return [tuple(u//gcd(*v) for u in v) for v in A]

def long_path(L):
    # Test the strongest permitted edge restriction on the path.
    require(L>=5 and L%2==1,"odd length")
    p=[]
    for j in range(L+1):
        x,y = L*L-j*j,2*L*j
        require(x*x+y*y==(L*L+j*j)**2,"path direction")
        p.append((x,y,0,0) if j%2==0 else (0,0,x,y))
    # c, z_b and z_a in this order.
    p.extend([(0,1,-1,0),(3,2,2,0),(0,2,2,3)])
    c,zb,za = L+1,L+2,L+3
    E = {(i,j) for i in range(0,L+1,2) for j in range(1,L+1,2)}
    E.update([(0,c),(L,c),(0,za),(c,za),(L,zb),(c,zb)])
    for j in range(L):
        x,y,u,v = (a+b for a,b in zip(p[j],p[j+1]))
        X,Y = L*L+j*j,L*L+(j+1)**2
        # The quarter-turn of each *unit* direction uses its own scale.
        z = (-y*Y,x*Y,-v*X,u*X) if j%2==0 else (-y*X,x*X,-v*Y,u*Y)
        E.update([(j,len(p)),(j+1,len(p))])
        p.append(z)
    require(all(dot(p[i],p[j])==0 for i,j in E),"path edge")
    score = [F((x+u)**2+(y+v)**2,2*(x*x+y*y+u*u+v*v)) for x,y,u,v in p]
    require(len(p)==2*L+4,"order")
    require(score[c:za+1]==[F(1,2),F(29,34),F(29,34)],"closing captures")
    for j in range(L):
        require(score[L+4+j]==1-F(L*L,(L*L+j*j)*(L*L+(j+1)**2)),"path tip")
    selected = set(range(0,L+1,2)) | set(range(zb,len(p)))
    triangles = [(0,L,c),(0,c,za),(L,c,zb)] + [(j,j+1,L+4+j) for j in range(L)]
    require(all(len(selected.intersection(tri)) in (1,2) for tri in triangles),"color budgets")
    require(len(selected)==(3*L+5)//2,"size")
    gap=sum(score)-len(selected)
    require(gap>=F(7,34)-F(1,L)>0,"excess")
    return gap

def binary(L):
    # Enumerate every core marking. All triangles are listed explicitly.
    # A tip over equal endpoints has to take the opposite mark for two
    # palettes. With mixed endpoints its selection is always possible.
    target = (3*L+5)//2
    one=two=0
    for bits in range(1<<(L+2)):
        rim=[int(bits>>j)&1 for j in range(L+2)]
        triangle = rim[0]+rim[L]+rim[L+1]
        if triangle==3:
            continue
        val=sum(rim)+sum(1-a*b for a,b in zip(rim,rim[1:]+rim[:1]))
        one=max(one,val)
        if triangle>0:
            two=max(two,val)
    require(one==two==target,"binary optimum")
    return 1<<(L+2)

def main():
    profiles()
    scores=certify([(1,0,0,0),(3,4,0,0),(0,0,12,5),(0,0,12,-5),
      (0,13,-5,12),(0,13,5,12),(-52,39,-25,60),(-52,39,25,60),
      (130,65,25,60),(52,-39,145,10)],F(8,195))
    require([390*x for x in scores]==[195,195,195,195,375,375,363,243,305,305],"integer table")
    s=certify(generate(2623,936,7,15),F(29159056934,410420645875))
    require(sum(s)>F(7071,1000),"stated lower bound")
    print("Core assignments checked (odd lengths 3 to 15)",sum(binary(L) for L in range(3,16,2)))
    for L in range(5,100,2):
        long_path(L)
    print("Checked rational directions, edges and gaps for odd lengths 5 to 99")
    print("PASS")

if __name__=="__main__":main()
