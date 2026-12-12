# Second, independent implementation: the ABSTRACT rule system (R),(B) of the paper, App. C (cl:switch-rules, cl:base-rule) (no weights at all),
# used (i) to cross-check longest runs of the concrete weighted gadget (C solver lpf on amp3 instances) and
# (ii) to maximise event counts used in the proof (free-period starts, dirty starts, switch flips).
import sys, subprocess, amp3
sys.setrecursionlimit(10**7)
X_OF={(-1,-1,-1):0,(1,-1,-1):2,(1,1,-1):4,(1,1,1):0,(-1,1,-1):2,(-1,-1,1):-4,(1,-1,1):-2,(-1,1,1):-2}
PROPER={(-1,-1,-1),(1,-1,-1),(1,1,-1),(1,1,1)}
class Sys:
    def __init__(self,N,base):
        self.N=N; self.n0,self.J0,self.h0=base
        self.adj=[[] for _ in range(self.n0)]
        for (u,v),w in self.J0.items(): self.adj[u].append((v,w)); self.adj[v].append((u,w))
    def moves(self,st):
        b,cf=st; N=self.N; out=[]
        x=[X_OF[g] for g in cf]
        # base
        top=None
        for i in range(N-1,-1,-1):
            if x[i]!=0: top=x[i]; break
        for j in range(self.n0):
            sj=1 if (b>>j)&1 else -1
            if top is None:
                f=self.h0[j]+sum(w*(1 if (b>>u)&1 else -1) for u,w in self.adj[j])
                ok = sj*f<0
            else:
                ok = (sj==1) if top>0 else (sj==-1)
            if ok: out.append(('b',(b^(1<<j),cf)))
        # switches
        for i in range(N):
            a,c,d=cf[i]; X=sum(x[i+1:])
            M0 = (b==0) and all(g==(-1,-1,-1) for g in cf[:i])
            pa = (c==1) or X<=0
            pc = (d==1) or (a==1 and X<=0 and M0)
            pd = (c==1) and X<=0
            if (a==1)!=pa: out.append(('s',(b,cf[:i]+((-a,c,d),)+cf[i+1:])))
            if (c==1)!=pc: out.append(('s',(b,cf[:i]+((a,-c,d),)+cf[i+1:])))
            if (d==1)!=pd: out.append(('s',(b,cf[:i]+((a,c,-d),)+cf[i+1:])))
        return out
    def allzero(self,st): return all(X_OF[g]==0 for g in st[1])
    def states(self):
        import itertools
        cfs=list(X_OF.keys())
        for b in range(1<<self.n0):
            for cf in itertools.product(cfs,repeat=self.N): yield (b,cf)
    def maximise(self,weight,starts=None):
        memo={}
        def L(st):
            if st in memo: return memo[st]
            memo[st]=-10**9   # cycle guard (should never be read)
            best=0
            for kind,nx in self.moves(st):
                r=weight(kind,st,nx)+L(nx)
                if r>best: best=r
            memo[st]=best; return best
        return max(L(s) for s in (starts if starts is not None else self.states()))
def conc(N,base):
    n,J,h,info=amp3.build(N,*base)
    out=subprocess.run(["./lpf"],input=amp3.dump(n,J,h),capture_output=True,text=True).stdout.split()
    d=dict(t.split('=') for t in out if '=' in t)
    return int(d['longest_any_start']),int(d['from_all_minus'])
def Lt(base):
    S=Sys(0,base); return S.maximise(lambda k,a,b:1,starts=[(0,())]), S.maximise(lambda k,a,b:1)
if __name__=="__main__":
    bases={'empty':amp3.base_empty(),'bias+3':amp3.base_bias(3,1),'bias-3':amp3.base_bias(3,-1),
           'IS(P3)':amp3.base_is(3,[(0,1),(1,2)]),'IS(K3)':amp3.base_is(3,[(0,1),(0,2),(1,2)]),'IS(ind3)':amp3.base_is(3,[]),
           'lock-yes':amp3.base_locked(2,1),'lock-no':amp3.base_locked(2,-1)}
    Nmax=int(sys.argv[1])
    for nm in sys.argv[2:]:
        base=bases[nm]; lt,lany=Lt(base); n0=base[0]
        for N in range(1,Nmax+1):
            if n0+3*N>19: continue
            S=Sys(N,base)
            clean=(0,tuple((-1,-1,-1) for _ in range(N)))
            one=lambda k,a,b:1
            A_any=S.maximise(one); A_clean=S.maximise(one,[clean])
            C_any,C_clean=conc(N,base)
            sw=S.maximise(lambda k,a,b: 1 if k=='s' else 0)
            proper=[s for s in S.states() if all(g in PROPER for g in s[1])]
            swp=S.maximise(lambda k,a,b: 1 if k=='s' else 0, proper)
            fs=lambda k,a,b: 1 if (S.allzero(b) and not S.allzero(a)) else 0
            dirty=lambda k,a,b: 1 if (S.allzero(b) and not S.allzero(a) and b[0]!=0) else 0
            F=S.maximise(fs); D=S.maximise(dirty)
            bound=8**N*(n0+1)+6*2**N+3*N+2**N*(lt+n0)+(N*N+2)*lany+n0
            print("%-9s N=%d n0=%d L_t=%d L_any=%d | longest any/clean: abstract %d/%d concrete %d/%d %s | lower 2^N*L_t=%d | switch flips max any=%d (<=8^N-1=%d) proper-start=%d (<=6*2^N+3N=%d) | free starts<=%d (2^N=%d) dirty starts<=%d (N^2+1=%d) | Thm bound %d"%(
                nm,N,n0,lt,lany,A_any,A_clean,C_any,C_clean,"OK" if (A_any,A_clean)==(C_any,C_clean) else "MISMATCH",2**N*lt,sw,8**N-1,swp,6*2**N+3*N,F,2**N,D,N*N+1,bound),flush=True)
