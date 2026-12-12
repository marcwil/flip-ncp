import itertools, random, sys
import numpy as np

def build(N, clauses):
    # clauses: list of lists of nonzero ints (+i / -i), variables 1..N
    m = len(clauses)
    names = [('c',j) for j in range(m)] + [('p',)]
    for i in range(1,N+1):
        names += [('q',i),('x',i),('y',i),('z',i)]
    names += [('v',)]
    idx = {nm:k for k,nm in enumerate(names)}
    n = len(names)
    J = np.zeros((n,n), dtype=object); h = [0]*n
    def addJ(a,b,w):
        J[a,b] += w; J[b,a] += w
    p = idx[('p',)]; v = idx[('v',)]
    for j,C in enumerate(clauses):
        c = idx[('c',j)]
        addJ(c,p,1); h[c] = -2*(len(C)-1)
        for lit in C:
            z = idx[('z',abs(lit))]
            addJ(c,z,-2 if lit>0 else 2)
    h[p] += m-1
    R = [p] + [idx[(t,i)] for i in range(1,N+1) for t in 'qxyz']
    for u in R:
        addJ(v,u,1); h[u] += 1
    h[v] = 1-len(R)
    rho = {}
    for i in range(1,N+1):
        Ri = [p] + [idx[(t,l)] for l in range(1,i) for t in 'qxyz']
        Ci = [idx[('c',j)] for j in range(m)]
        r = {}
        for u in Ri+Ci:
            r[u] = abs(h[u]) + sum(abs(J[u,w]) for w in range(n)) + 1
        rho[i] = r
        q,x,y,z = (idx[(t,i)] for t in 'qxyz')
        for u in Ri:
            addJ(u,q,r[u]); addJ(u,x,-2*r[u]); addJ(u,y,-r[u]); addJ(u,z,2*r[u])
        for u in Ci:
            addJ(u,x,-r[u]); addJ(u,y,-r[u]); addJ(u,z,2*r[u])
        HR = sum(r[u] for u in Ri); HC = sum(r[u] for u in Ci); H = HR+HC; X = 2*HR+HC
        P = 2*sum(1 for C in clauses if any(abs(l)==i for l in C))
        addJ(q,x,X+1); addJ(x,y,X+1); addJ(y,z,X+H+1+P)
        h[q] += X+2-HR; h[x] += X+1; h[y] += P+1
    return names, idx, J, h, R

def fields(J,h,s):
    n=len(h)
    return [h[u]+sum(J[u,w]*s[w] for w in range(n) if J[u,w]) for u in range(n)]
