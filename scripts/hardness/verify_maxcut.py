# Check Lmax(G') = m + maxcut(G0) + n0 for the subdivision+anchor construction, by brute force.
import itertools, random
def Lmax(n,edges):
    N=1<<n; F=[sum(w for i,j,w in edges if (s>>i&1)!=(s>>j&1)) for s in range(N)]
    best=[0]*N
    for s in sorted(range(N),key=lambda s:-F[s]):
        best[s]=max([best[s^(1<<i)]+1 for i in range(n) if F[s^(1<<i)]>F[s]]+[0])
    return max(best)
random.seed(3); bad=0; cnt=0
for trial in range(40):
    n0=random.randint(2,5)
    allE=list(itertools.combinations(range(n0),2))
    E0=random.sample(allE,random.randint(1,min(len(allE),6)))
    m=len(E0); deg=max(sum(1 for e in E0 if u in e) for u in range(n0))
    edges=[(u,n0+u,deg+1) for u in range(n0)]
    for k,(u,v) in enumerate(E0):
        e=2*n0+k; edges+= [(e,u,1),(e,v,-1)]
    mc=max(sum(1 for u,v in E0 if (s>>u&1)!=(s>>v&1)) for s in range(1<<n0))
    l=Lmax(2*n0+m,edges); cnt+=1
    if l!=m+mc+n0: bad+=1; print("MISMATCH",n0,E0,l,m+mc+n0)
print("checked",cnt,"mismatches",bad)
