# Earlier version of the amplifier, kept because amp3.py builds its test bases base_is() with build(0, ...).
# The amplifier of the paper is amp3.py; this file's levels are not the paper's gadget.
# Ordered amplifier A(N; base): field model (maximise E = sum J s s + sum h s).
# base: s "u"-vertices with conflict graph `edges`, r followers each (follower up iff own u up and all conflict-nbrs down).
# Each level: switches a (biased, fires spontaneously), c (fires iff a up and everything below at -1), d (follows c; release).
# Couplings to every lower vertex j: a:-rho_j, c:-rho_j, d:+2rho_j  (net 0 when a=c=d; pushes j to -1 otherwise in prefix configs).
import sys
def build(N,s,r,edges):
    J={}; h=[]; tot=[]; names=[]
    def addv(nm): h.append(0); tot.append(0); names.append(nm); return len(h)-1
    def addJ(u,v,w):
        if w==0: return
        k=(min(u,v),max(u,v)); J[k]=J.get(k,0)+w; tot[u]+=abs(w); tot[v]+=abs(w)
    def addh(u,w): h[u]+=w; tot[u]+=abs(w)
    U=[addv('u%d'%i) for i in range(s)]
    nb={i:[] for i in range(s)}
    for (i,j) in edges: nb[i].append(j); nb[j].append(i)
    M=2*r*(max([len(nb[i]) for i in range(s)]+[0])+1)+1
    for (i,j) in edges: addJ(U[i],U[j],-M)
    for i in range(s): addh(U[i],M*(1-len(nb[i])))
    for i in range(s):
        for q in range(r):
            f=addv('f%d_%d'%(i,q)); addJ(f,U[i],1)
            for v in nb[i]: addJ(f,U[v],-1)
            addh(f,-len(nb[i]))   # field = s_u - sum s_v + (1-A-d) with A=1
    low=list(range(len(h))); rho={j:None for j in low}   # None -> tot+1 at use time
    for i in range(N):
        r_={j:(tot[j]+1 if rho[j] is None else rho[j]) for j in low}
        W=sum(r_.values())
        a=addv('a%d'%i); c=addv('c%d'%i); d=addv('d%d'%i)
        for j in low: addJ(a,j,-r_[j]); addJ(c,j,-r_[j]); addJ(d,j,2*r_[j])
        rpa=W+1; rpc=1; rpd=2*W+1
        Jac=2*N*rpa+1; Jcd=max(2*W+2*N*rpd+2, Jac+W+2*N*rpc+1)+1
        addJ(a,c,Jac); addJ(c,d,Jcd)
        addh(a,W+Jac+1); addh(c,Jcd-Jac-W+1); addh(d,2*W+1-Jcd)
        low+=[a,c,d]; rho[a]=rpa; rho[c]=rpc; rho[d]=rpd
    return len(h),J,h,names
def dump(n,J,h):
    out=["%d %d"%(n,len(J))]+["%d %d %d"%(u,v,w) for (u,v),w in J.items()]+[' '.join(map(str,h))]
    return '\n'.join(out)+'\n'
if __name__=="__main__":
    import subprocess
    bases={'empty':(0,0,[]),'ind2r1':(2,1,[]),'K2r1':(2,1,[(0,1)]),'ind3r1':(3,1,[]),'K3r1':(3,1,[(0,1),(0,2),(1,2)]),'ind2r2':(2,2,[]),'K2r2':(2,2,[(0,1)])}
    for nm in sys.argv[2:]:
        s,r,E=bases[nm]
        for N in range(0,int(sys.argv[1])+1):
            n,J,h,names=build(N,s,r,E)
            if n==0 or n>25: continue
            res=subprocess.run(["./lpf"],input=dump(n,J,h),capture_output=True,text=True).stdout.strip()
            print(nm,"N=%d"%N,res,"maxJ=%d"%max([abs(w) for w in J.values()]+[0]),flush=True)
