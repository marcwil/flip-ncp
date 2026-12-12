# Forced counter gadget B_phi.  Vertices: clauses 0..m-1, p=m, level i (1..N): q,x,y,z = m+1+4(i-1)+{0,1,2,3}, v last.
# Field instance: flip of u improving iff sigma_u*phi_u<0, phi_u=h_u+sum_w J_uw sigma_w. Start: all -1.
import itertools, random, subprocess, sys
A_LIT=2; B_P=1
def build(N,clauses):
    m=len(clauses); p=m; n=m+1+4*N+1; v=n-1
    Q=lambda i:m+1+4*(i-1); X=lambda i:Q(i)+1; Y=lambda i:Q(i)+2; Z=lambda i:Q(i)+3
    J=[[0]*n for _ in range(n)]; h=[0]*n
    def add(a,b,w): J[a][b]+=w; J[b][a]+=w
    def omega(j): return abs(h[j])+sum(abs(w) for w in J[j])
    # base
    for j,cl in enumerate(clauses):
        add(j,p,B_P); h[j]-=A_LIT*(len(cl)-1)
        for lit in cl:
            i=abs(lit); add(j,Z(i), -A_LIT if lit>0 else A_LIT)   # positive literal false iff z down
    h[p]+=B_P*(m-1)
    # flag v reads p and all switches (weight 1), compensated by fields +1
    R_all=[p]+[Q(i)+k for i in range(1,N+1) for k in range(4)]
    for j in R_all: add(v,j,1); h[j]+=1
    h[v]+= -len(R_all)+1
    for i in range(1,N+1):
        Rset=[p]+[Q(l)+k for l in range(1,i) for k in range(4)]
        Cset=list(range(m))
        rho={j:1+omega(j) for j in Rset+Cset}
        for j in Rset:
            add(Q(i),j, rho[j]); add(X(i),j,-2*rho[j]); add(Y(i),j,-rho[j]); add(Z(i),j,2*rho[j])
        for j in Cset:
            add(X(i),j,-rho[j]); add(Y(i),j,-rho[j]); add(Z(i),j,2*rho[j])
        HR=sum(rho[j] for j in Rset); HC=sum(rho[j] for j in Cset); H=HR+HC; XX=2*HR+HC
        P=A_LIT*sum(1 for cl in clauses for lit in cl if abs(lit)==i)
        Jqx=XX+1; Jxy=XX+1; Jyz=XX+H+1+P
        add(Q(i),X(i),Jqx); add(X(i),Y(i),Jxy); add(Y(i),Z(i),Jyz)
        h[Q(i)]+= -HR+1+Jqx
        h[X(i)]+= XX+1
        h[Y(i)]+= -H+1-Jxy+Jyz
    return n,J,h,v
def unsat(N,clauses):
    for bits in itertools.product([0,1],repeat=N):
        if all(any((bits[abs(l)-1]==1)==(l>0) for l in cl) for cl in clauses): return False
    return True
def write(n,J,h,v,fn):
    with open(fn,"w") as f:
        f.write(f"{n} {v}\n"+" ".join(map(str,h))+"\n")
        for r in J: f.write(" ".join(map(str,r))+"\n")
if __name__=="__main__":
    rng=random.Random(int(sys.argv[1])); tot=0; bad=0; nu=0; maxw=0
    for (N,mlo,mhi,reps) in [(1,1,3,40),(2,1,5,150),(3,2,7,150),(4,3,7,40)]:
        for _ in range(reps):
            m=rng.randint(mlo,mhi); cls=[]
            for _ in range(m):
                w=rng.randint(1,min(3,N)); vs=rng.sample(range(1,N+1),w)
                cls.append([x if rng.random()<0.5 else -x for x in vs])
            n,J,h,v=build(N,cls); write(n,J,h,v,"inst.txt")
            maxw=max(maxw,max(max(abs(w) for w in r) for r in J))
            out=subprocess.run(["./bfs","inst.txt"],capture_output=True,text=True).stdout.split()
            flag=int(out[0]); u=unsat(N,cls); tot+=1; nu+=u
            if flag!=int(u): bad+=1; print("MISMATCH",N,cls,flag,u,out)
    print("instances",tot,"unsat",nu,"mismatches",bad,"max |J|",maxw)
