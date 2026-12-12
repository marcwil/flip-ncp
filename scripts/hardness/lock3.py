# End-to-end toy of the chain  (B,q0,v) --lock--> S --amplifier--> A(N;S)  as in the paper, Sec. 5 (lem:lock, lem:amplifier).
#  B = single vertex v with field 3*vs (vs=+1: v can rise from q0 = -1 "yes"; vs=-1: v never rises "no").
#  D = counter D(M,1) of gen.py (pure Max-Cut, J=-w), locked by fields -lam_j and a lock vertex a* (ferro lam_j), eta=1.
import sys, gen, amp3, abstract3
def base(M,vs):
    nD,eD=gen.build(M,1)
    J={}; h=[0]*(nD+2); v=nD; A=nD+1
    tot=[0]*nD
    for (x,y),w in eD.items(): J[(min(x,y),max(x,y))]=-w; tot[x]+=abs(w); tot[y]+=abs(w)
    lam=[tot[j]+1 for j in range(nD)]
    for j in range(nD): J[(j,A)]=lam[j]; h[j]-=lam[j]
    h[A]=sum(lam); J[(v,A)]=1; h[v]=3*vs
    return nD+2,J,h
if __name__=="__main__":
    for M in (1,2):
        for vs in (1,-1):
            b=base(M,vs); lt,lany=abstract3.Lt(b)
            for N in (0,1,2,3):
                if b[0]+3*N>19: continue
                if N==0: print("M=%d %s N=0: L_t=%d L_any=%d"%(M,"yes" if vs>0 else "no ",lt,lany)); continue
                S=abstract3.Sys(N,b); one=lambda k,x,y:1
                clean=(0,tuple((-1,-1,-1) for _ in range(N)))
                Aany=S.maximise(one); Acl=S.maximise(one,[clean]); C=abstract3.conc(N,b)
                print("M=%d %s N=%d: any/clean abstract %d/%d concrete %d/%d %s ; 2^N*L_t=%d"%(M,"yes" if vs>0 else "no ",N,Aany,Acl,C[0],C[1],"OK" if C==(Aany,Acl) else "MISMATCH",2**N*lt),flush=True)
