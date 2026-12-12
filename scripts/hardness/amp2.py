# Earlier version of the amplifier, kept because amp3.py builds its test base base_locked() with build(0, ...).
# The amplifier of the paper is amp3.py; this file's levels are not the paper's gadget.
# Generic-base test of the ordered amplifier: base = locked mini-counter.
#   base vertices: D = amp.build(M, empty) (3M switches), lock vertex a* (ferro lam_j to each D vertex, fields -lam_j on D),
#   a* field = sum(lam) + eta*bias_sign : bias_sign=+1 -> a* fires from the all-minus state ("yes-like"), -1 -> never from all-minus ("no-like").
# Then wrap with N ordered levels (a,c,d) exactly as in amp.py.
import sys, subprocess, amp
def build(N,M,sign,Ntot=None):
    n0,J0,h0,nm0=amp.build(M,0,0,[])
    J=dict(J0); h=list(h0); names=list(nm0)
    tot=[0]*n0
    for (u,v),w in J.items(): tot[u]+=abs(w); tot[v]+=abs(w)
    for v in range(n0): tot[v]+=abs(h[v])
    def addv(nm): h.append(0); tot.append(0); names.append(nm); return len(h)-1
    def addJ(u,v,w):
        k=(min(u,v),max(u,v)); J[k]=J.get(k,0)+w; tot[u]+=abs(w); tot[v]+=abs(w)
    def addh(u,w): h[u]+=w; tot[u]+=abs(w)
    lam=[tot[v]+1 for v in range(n0)]
    A=addv('lock')
    for v in range(n0): addJ(A,v,lam[v]); addh(v,-lam[v])
    addh(A,sum(lam)+sign)
    low=list(range(len(h))); rho={j:None for j in low}
    NN=N if Ntot is None else Ntot
    for i in range(N):
        r_={j:(tot[j]+1 if rho[j] is None else rho[j]) for j in low}; W=sum(r_.values())
        a=addv('a%d'%i); c=addv('c%d'%i); d=addv('d%d'%i)
        for j in low: addJ(a,j,-r_[j]); addJ(c,j,-r_[j]); addJ(d,j,2*r_[j])
        rpa=W+1; rpc=1; rpd=2*W+1
        Jac=2*NN*rpa+1; Jcd=max(2*W+2*NN*rpd+2, Jac+W+2*NN*rpc+1)+1
        addJ(a,c,Jac); addJ(c,d,Jcd)
        addh(a,W+Jac+1); addh(c,Jcd-Jac-W+1); addh(d,2*W+1-Jcd)
        low+=[a,c,d]; rho[a]=rpa; rho[c]=rpc; rho[d]=rpd
    return len(h),J,h,names
if __name__=="__main__":
    M=int(sys.argv[1])
    for sign in (+1,-1):
        for N in range(0,int(sys.argv[2])+1):
            n,J,h,names=build(N,M,sign)
            if n>24: continue
            res=subprocess.run(["./lpf"],input=amp.dump(n,J,h),capture_output=True,text=True).stdout.strip()
            print("lockedD(M=%d) %s N=%d"%(M,"yes-like" if sign>0 else "no-like ",N),res,flush=True)
