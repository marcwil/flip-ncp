import sys, random, itertools
import numpy as np
sys.path.insert(0, sys.argv[0].rsplit('/',1)[0])
from fc_mut import build

def check(N, clauses):
    names, idx, J, h, R = build(N, clauses)
    n = len(names); m = len(clauses)
    Ji = np.array(J, dtype=np.int64); hi = np.array(h, dtype=np.int64)
    assert np.abs(Ji).max() < 2**40
    v = idx[('v',)]
    k = n-1
    S = ((np.arange(2**k)[:,None] >> np.arange(k)[None,:]) & 1)*2-1
    S = np.concatenate([S, -np.ones((2**k,1),dtype=np.int64)],axis=1)  # v down (v is last)
    F = S @ Ji.T + hi   # fields
    bad = 0
    if (F==0).any():
        print("ZERO FIELD", N, clauses); bad += 1
    up = S==1
    def col(nm): return idx[nm]
    th = {}; thp = {}
    for i in range(1,N+1):
        q,x,y,z = (S[:,col((t,i))] for t in 'qxyz')
        th[i] = -q+2*x+y-2*z; thp[i] = x+y-2*z
    pred = np.zeros_like(F)
    for u,nm in enumerate(names):
        if nm[0]=='v':
            allup = up[:,[col(('p',))]+[col((t,i)) for i in range(1,N+1) for t in 'qxyz']].all(1)
            pred[:,u] = np.where(allup,1,-1); continue
        lvl = nm[1] if nm[0] in 'qxyz' else 0
        isC = nm[0]=='c'
        pushsign = np.zeros(2**k,dtype=np.int64); pushed = np.zeros(2**k,bool)
        for kk in range(N, lvl, -1):
            t = thp[kk] if isC else th[kk]
            newp = (~pushed) & (t!=0)
            pushsign[newp] = -np.sign(t[newp]); pushed |= newp
        # unpushed rules
        if isC:
            C = clauses[nm[1]]
            fals = np.ones(2**k,bool)
            for l in C:
                zz = S[:,col(('z',abs(l)))]
                fals &= (zz==-1) if l>0 else (zz==1)
            r = np.where(fals,1,-1)
        elif nm[0]=='p':
            r = np.where(up[:,[col(('c',j)) for j in range(m)]].any(1) if m else np.zeros(2**k,bool),1,-1)
        else:
            i = lvl
            below = [col(('c',j)) for j in range(m)] + [col(('p',))] + [col((t,l)) for l in range(1,i) for t in 'qxyz']
            Ri = [col(('p',))] + [col((t,l)) for l in range(1,i) for t in 'qxyz']
            U = lambda t: up[:,col((t,i))]
            if nm[0]=='q': r = np.where(U('x') | up[:,Ri].all(1),1,-1)
            elif nm[0]=='x': r = np.where(U('q') | U('y'),1,-1)
            elif nm[0]=='z': r = np.where(U('y'),1,-1)
            elif nm[0]=='y':
                alldown = (~up[:,below]).all(1)
                r = np.where(U('z'),1,np.where(~U('x'),-1,np.where(alldown,1,-1)))
        pred[:,u] = np.where(pushed, pushsign, r)
    mism = (np.sign(F) != pred)
    if mism.any():
        bad += 1
        rows, cols = np.nonzero(mism)
        print("MISMATCH", N, clauses, names[cols[0]], S[rows[0]].tolist(), F[rows[0],cols[0]])
    return bad, 2**k

random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
tot=0; states=0
for trial in range(int(sys.argv[2]) if len(sys.argv)>2 else 40):
    N = random.randint(1,3); m = random.randint(1,5 if N<3 else 4)
    cl=[]
    for _ in range(m):
        w = random.randint(1,min(3,N)); vs = random.sample(range(1,N+1),w)
        cl.append([x*random.choice([1,-1]) for x in vs])
    b,s = check(N,cl); tot+=b; states+=s
print("bad instances:",tot,"states checked:",states)
