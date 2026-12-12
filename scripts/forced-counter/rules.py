import random, sys, itertools
import fc
def check(N,cls):
    n,J,h,v=fc.build(N,cls); m=len(cls); p=m
    Q=lambda i:m+1+4*(i-1)
    bad=0
    for s in range(1<<(n-1)):          # v down
        sg=[1 if (s>>j)&1 else -1 for j in range(n)]
        th=[0]*(N+2); thp=[0]*(N+2)
        for i in range(1,N+1):
            q,x,y,z=(sg[Q(i)+k] for k in range(4))
            th[i]=-q+2*x+y-2*z; thp[i]=x+y-2*z
        def phi(j): return h[j]+sum(J[j][u]*sg[u] for u in range(n))
        def expect(j,lvl,kind):
            T=thp if kind=='c' else th
            for k in range(N,lvl,-1):
                if T[k]!=0: return -1 if T[k]>0 else 1
            if kind=='c':
                return 1 if all((sg[Q(abs(l))+3]==1)!=(l>0) for l in cls[j]) else -1
            if kind=='p': return 1 if any(sg[c]==1 for c in range(m)) else -1
            q,x,y,z=(sg[Q(lvl)+k] for k in range(4))
            Rup=sg[p]==1 and all(sg[Q(l)+k]==1 for l in range(1,lvl) for k in range(4))
            lowdown=all(sg[u]==-1 for u in range(Q(lvl)))
            if kind=='q': return 1 if (x==1 or Rup) else -1
            if kind=='x': return 1 if (q==1 or y==1) else -1
            if kind=='y':
                if z==1: return 1
                if x==-1: return -1
                return 1 if lowdown else -1
            if kind=='z': return 1 if y==1 else -1
        items=[(c,0,'c') for c in range(m)]+[(p,0,'p')]+[(Q(i)+k,i,'qxyz'[k]) for i in range(1,N+1) for k in range(4)]
        for (j,lvl,kind) in items:
            f=phi(j); e=expect(j,lvl,kind)
            if f==0 or (f>0)!=(e>0): bad+=1
    return bad,1<<(n-1)
rng=random.Random(7); tot=0; bad=0; states=0
for (N,mlo,mhi,reps) in [(1,1,3,10),(2,1,4,12),(3,2,3,3)]:
    for _ in range(reps):
        m=rng.randint(mlo,mhi); cls=[]
        for _ in range(m):
            w=rng.randint(1,min(3,N)); vs=rng.sample(range(1,N+1),w)
            cls.append([x if rng.random()<0.5 else -x for x in vs])
        b,st=check(N,cls); tot+=1; bad+=b; states+=st
print("instances",tot,"states",states,"rule violations",bad)
