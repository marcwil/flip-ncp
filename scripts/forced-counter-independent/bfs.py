import sys, random, itertools
sys.path.insert(0, sys.argv[0].rsplit('/',1)[0])
from fc import build

def run(N, clauses, cap=3_000_000):
    names, idx, J, h, R = build(N, clauses)
    n=len(names); v=idx[('v',)]
    adj=[[(w,int(J[u,w])) for w in range(n) if J[u,w]] for u in range(n)]
    hh=[int(x) for x in h]
    zs=[idx[('z',i)] for i in range(1,N+1)]
    def bits(s): return sum(((s>>zs[i-1])&1)<<(i-1) for i in range(1,N+1))
    def sat_by(x,C): return any(((x>>(abs(l)-1))&1)==(1 if l>0 else 0) for l in C)
    start=0; seen={start}; st=[start]; flag=False; viol=0
    while st:
        s=st.pop()
        x=bits(s)
        for u in range(n):
            su = 1 if (s>>u)&1 else -1
            f = hh[u]+sum(w*(1 if (s>>t)&1 else -1) for t,w in adj[u])
            if su*f<0:
                if u==v: flag=True; continue
                t=s^(1<<u)
                nm=names[u]
                if nm[0]=='c' and su==-1 and sat_by(x,clauses[nm[1]]): viol+=1
                if nm[0]=='z' and su==-1:
                    i=nm[1]; nx=bits(t)
                    if nx!=x+1: viol+=1
                if nm[0]=='z' and su==1: viol+=1   # a z never falls in our closure
                if t not in seen:
                    seen.add(t); st.append(t)
                    if len(seen)>cap: return None,len(seen),viol
    return flag,len(seen),viol

def unsat(N,cl):
    return not any(all(any(((x>>(abs(l)-1))&1)==(1 if l>0 else 0) for l in C) for C in cl) for x in range(2**N))

random.seed(int(sys.argv[1])); T=int(sys.argv[2]); agree=0; nun=0; bad=0; vio=0
for _ in range(T):
    N=random.randint(1,4); m=random.randint(1,7)
    cl=[]
    for _ in range(m):
        w=random.randint(1,min(3,N)); vs=random.sample(range(1,N+1),w)
        cl.append([a*random.choice([1,-1]) for a in vs])
    f,sz,viol=run(N,cl)
    u=unsat(N,cl); nun+=u; vio+=viol
    if f is None: print("cap",N,cl); continue
    if f==u: agree+=1
    else: bad+=1; print("DISAGREE",N,cl,f,u)
print("agree",agree,"bad",bad,"unsat",nun,"closure-violations",vio)
