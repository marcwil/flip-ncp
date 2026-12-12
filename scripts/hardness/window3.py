# Per-window lemma check: with all switches of levels > i frozen (no upper flip), level i flips at most 6 times
# (over all states, all bases tested, all runs). Also: flips of level-i switches while X_{>i} stays >= 2 (<=6) / <= 0 (<=6).
import sys, abstract3, amp3
from abstract3 import Sys, X_OF
def per_window(N,base,i):
    S=Sys(N,base)
    memo={}
    def lvl(a,b):   # which level flipped (or None for base)
        for l in range(N):
            if a[1][l]!=b[1][l]: return l
        return None
    def L(st):
        if st in memo: return memo[st]
        best=0
        for kind,nx in S.moves(st):
            l=lvl(st,nx)
            if l is not None and l>i: continue      # upper switches frozen
            r=(1 if l==i else 0)+L(nx)
            if r>best: best=r
        memo[st]=best; return best
    return max(L(s) for s in S.states())
bases={'empty':amp3.base_empty(),'bias+2':amp3.base_bias(2,1),'bias-2':amp3.base_bias(2,-1),'IS(P3)':amp3.base_is(3,[(0,1),(1,2)]),'lock-no':amp3.base_locked(2,-1)}
for nm,base in bases.items():
    for N in (1,2,3,4):
        if base[0]+3*N>15: continue
        print(nm,"N=%d"%N,"max flips of level i within one window, i=1..N:",[per_window(N,base,i) for i in range(N)],flush=True)
