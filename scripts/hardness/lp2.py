# Independent check: longest improving path via DP over cuts sorted by cut weight (no recursion),
# cut weight computed directly from the definition; also replays the intended run of D(N,k).
import sys
def load(fn):
    L=open(fn).read().split('\n'); n,m=map(int,L[0].split())
    E=[tuple(map(int,l.split())) for l in L[1:] if l.strip()]
    return n,E
def cutw(s,E): return sum(w for u,v,w in E if ((s>>u)^(s>>v))&1)
def longest(n,E):
    F=[cutw(s,E) for s in range(1<<n)]
    order=sorted(range(1<<n),key=lambda s:-F[s])
    best=[0]*(1<<n)
    for s in order:
        b=0; fs=F[s]
        for v in range(n):
            t=s^(1<<v)
            if F[t]>fs and best[t]+1>b: b=best[t]+1
        best[s]=b
    return max(best)
def intended(N,k,n,E):
    # vertices per level: k blocks of (a,al,b,bl); state bit=1 means '+'
    s=0; cnt=0
    def flip(v):
        nonlocal s,cnt
        t=s^(1<<v); assert cutw(t,E)>cutw(s,E),"non-improving"; s=t; cnt+=1
    def run(i):  # run levels 0..i-1 from all-zero on those levels
        if i==0: return
        run(i-1)
        base=4*k*(i-1)
        for p in range(k):
            a=base+4*p; b=a+2
            flip(a)
            for j in range(base):      # reset lower levels to 0
                if (s>>j)&1: flip(j)
            flip(b)
            run(i-1)
    run(N); return cnt
for fn in sys.argv[1:]:
    n,E=load(fn); N,k=map(int,fn[:-4].split('_')[1:])
    print(fn,"n=",n,"longest=",longest(n,E) if n<=20 else "skip","intended_run=",intended(N,k,n,E))
