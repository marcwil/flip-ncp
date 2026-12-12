import sys, random
import gen  # gen.py in this folder
def analyse(n,J,h):
    # returns longest[] over all states (state bit=1 means +1), via DP in energy order
    nb=[[] for _ in range(n)]
    for (a,b),w in J.items():
        if w: nb[a].append((b,w)); nb[b].append((a,w))
    def field(s,v):
        f=h[v]
        for (u,w) in nb[v]: f+= w if (s>>u)&1 else -w
        return f
    def energy(s):
        e=0
        for (a,b),w in J.items():
            e+= w if ((s>>a)&1)==((s>>b)&1) else -w
        for v in range(n): e+= h[v] if (s>>v)&1 else -h[v]
        return e
    order=sorted(range(1<<n),key=energy,reverse=True)
    L=[0]*(1<<n)
    for s in order:
        best=0
        for v in range(n):
            sv=1 if (s>>v)&1 else -1
            if sv*field(s,v)<0:
                c=1+L[s^(1<<v)]
                if c>best: best=c
        L[s]=best
    return L
def reach_flag(n,J,h,v):
    # can some run from all -1 flip v?
    nb=[[] for _ in range(n)]
    for (a,b),w in J.items():
        if w: nb[a].append((b,w)); nb[b].append((a,w))
    seen={0}; st=[0]
    while st:
        s=st.pop()
        for u in range(n):
            f=h[u]
            for (x,w) in nb[u]: f+= w if (s>>x)&1 else -w
            su=1 if (s>>u)&1 else -1
            if su*f<0:
                if u==v: return True
                t=s^(1<<u)
                if t not in seen: seen.add(t); st.append(t)
    return False
def trial(nB,Np,rng):
    JB={}; hB=[rng.randint(-4,4) for _ in range(nB)]
    for a in range(nB):
        for b in range(a+1,nB):
            if rng.random()<0.8: JB[(a,b)]=rng.randint(-4,4)
    v=0
    flag=reach_flag(nB,JB,hB,v)
    # B' = 3B + g*
    g=nB
    J1={k:3*w for k,w in JB.items()}; h1=[3*x for x in hB]+[0]; J1[(v,g)]=1
    ell=max(analyse(nB+1,J1,h1))
    nD,eD=gen.build(Np,1); off=nB+1; n=nB+1+nD
    J=dict(J1); h=h1+[0]*nD; tot=[0]*nD
    for (x,y),w in eD.items():
        J[(off+min(x,y),off+max(x,y))]=-w; tot[x]+=abs(w); tot[y]+=abs(w)
    lam=[t+1 for t in tot]
    for j in range(nD): J[(g,off+j)]=lam[j]; h[off+j]=-lam[j]
    h[g]=sum(lam)
    JD={(min(x,y),max(x,y)):-w for (x,y),w in eD.items()}
    LD=max(analyse(nD,JD,[0]*nD))
    L=analyse(n,J,h); Lam=max(L); Lt=L[0]
    ok = Lam<=4*ell+1+nD+2*LD
    if flag: ok = ok and Lt>=2**(Np+1)
    else: ok = ok and Lt<=ell
    return ok,(flag,ell,LD,Lam,Lt)
rng=random.Random(1); bad=0; cnt=0; fl=0; mx=0
for nB,Np,reps in [(2,1,200),(3,1,300),(4,1,300),(5,1,150),(3,2,60),(4,2,40)]:
    for _ in range(reps):
        ok,info=trial(nB,Np,rng); cnt+=1; fl+=info[0]
        mx=max(mx,info[3]/(4*info[1]+1+4*Np+2*info[2]))
        if not ok: bad+=1; print("VIOLATION",nB,Np,info)
print("instances",cnt,"flag-yes",fl,"violations",bad,"max ratio Lam/bound",mx)
