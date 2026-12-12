# Amplifier A(N;S), version 3 (the gadget of the paper, Sec. 5.5 and App. C.1, sec:amp:weights). Field model: maximise
#   E(s) = sum_{u<v} J_uv s_u s_v + sum_v h_v s_v ;  local field phi_v = h_v + sum_u J_uv s_u ; flipping v improves iff s_v*phi_v < 0.
# Base S = (n0, J0, h0) with reset state t = all -1.  Levels i = 1..N, switches a_i, c_i, d_i.
import sys
def build(N, n0, J0, h0):
    J=dict(J0); h=list(h0); n=n0
    tot=[abs(x) for x in h]
    for (u,v),w in J.items(): tot[u]+=abs(w); tot[v]+=abs(w)
    q=2*N+1; Q=q**N
    def addv(): h.append(0); tot.append(0); return len(h)-1
    def addJ(u,v,w):
        k=(min(u,v),max(u,v)); J[k]=J.get(k,0)+w; tot[u]+=abs(w); tot[v]+=abs(w)
    low=[]            # list of (vertex, kind) ; kind 'base' or fixed upper-coupling weight
    fixed={}          # rho' for switches
    info=[]           # per level: dict
    base=list(range(n0))
    for i in range(1,N+1):
        rho={}
        for j in base: rho[j]=tot[j]+Q          # hierarchical for base vertices
        for j in fixed: rho[j]=fixed[j]
        W=sum(rho.values())
        mu=q**(N-i)
        ra=max(W+1,Q); rc=mu; rd=max(2*W+1,Q)
        Jac=2*N*ra+1
        Jcd=max(2*W+2*N*rd, Jac+W+2*N*rc)+1
        a=addv(); c=addv(); d=addv()
        for j,r in rho.items(): addJ(a,j,-r); addJ(c,j,-r); addJ(d,j,2*r)
        addJ(a,c,Jac); addJ(c,d,Jcd)
        h[a]+=Jac+W+1; h[c]+=Jcd-Jac-W+mu; h[d]+=2*W+1-Jcd
        fixed[a]=ra; fixed[c]=rc; fixed[d]=rd
        info.append(dict(a=a,c=c,d=d,rho=rho,W=W))
    return len(h),J,h,info
def dump(n,J,h):
    return "%d %d\n"%(n,len(J))+"".join("%d %d %d\n"%(u,v,w) for (u,v),w in J.items())+' '.join(map(str,h))+'\n'
# ---- bases (reset state all -1) ----
def base_empty(): return 0,{},[]
def base_is(s,edges,r=0):
    # independent-set gadget: u up allowed iff no neighbour up; r followers per u
    import amp
    n,J,h,_=amp.build(0,s,r,edges); return n,J,h
def base_locked(M,sign):
    import amp2
    n,J,h,_=amp2.build(0,M,sign); return n,J,h
def base_bias(s,sign):   # s isolated vertices with field sign: sign=+1 each rises once from t; -1: stable at t
    return s,{},[sign]*s
