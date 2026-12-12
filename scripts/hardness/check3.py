# Brute-force verification of the local rules (R) and the base rule (B) of the paper, App. C (cl:switch-rules, cl:base-rule), on all states.
import sys, itertools, amp3
def check(N,base,name):
    n0,J0,h0=base
    n,J,h,info=amp3.build(N,n0,J0,h0)
    adj=[[] for _ in range(n)]
    for (u,v),w in J.items(): adj[u].append((v,w)); adj[v].append((u,w))
    adj0=[[] for _ in range(n0)]
    for (u,v),w in J0.items(): adj0[u].append((v,w)); adj0[v].append((u,w))
    bad=0; cnt=0
    for bits in range(1<<n):
        s=[1 if (bits>>v)&1 else -1 for v in range(n)]
        phi=lambda v: h[v]+sum(w*s[u] for u,w in adj[v])
        x=[s[L['a']]+s[L['c']]-2*s[L['d']] for L in info]
        for i,L in enumerate(info):
            X=sum(x[i+1:]); M=sum(r for j,r in L['rho'].items() if s[j]==1)
            a,c,d=s[L['a']],s[L['c']],s[L['d']]
            pa = (c==1) or X<=0
            pc = (d==1) or (a==1 and X<=0 and M==0)
            pd = (c==1) and X<=0
            for v,p in ((L['a'],pa),(L['c'],pc),(L['d'],pd)):
                f=phi(v); cnt+=1
                if f==0 or (f>0)!=p: bad+=1
        for j in range(n0):
            f=phi(j); top=[xi for xi in x if xi!=0]
            f0=h0[j]+sum(w*s[u] for u,w in adj0[j]); cnt+=1
            if top:
                if f==0 or (f>0)!=(top[-1]<0): bad+=1      # pushed to -1 iff top nonzero x is positive
            else:
                if f!=f0: bad+=1
    print("%-14s N=%d n=%d: checked %d (vertex,state) pairs, violations of rules (R),(B): %d ; max|J|=%d"%(name,N,n,cnt,bad,max([abs(w) for w in J.values()]+[0])))
for N in (1,2,3):
    check(N,amp3.base_empty(),"empty")
    check(N,amp3.base_bias(2,1),"bias+2")
    check(N,amp3.base_is(3,[(0,1),(1,2)]),"IS(P3)")
    if N<=2: check(N,amp3.base_locked(2,-1),"locked-no")
check(4,amp3.base_empty(),"empty"); check(4,amp3.base_bias(2,-1),"bias-2"); check(5,amp3.base_empty(),"empty")
