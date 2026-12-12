# Generator for counter D(N,k): N levels, k switch pairs per level, each switch has an anchor leaf.
# Max-Cut weights (integers). Output: n, then edge list "u v w".
import sys
def build(N,k):
    verts=[]  # (level, kind) ; index = position
    edges={}
    tot=[]    # sum |w| of incident edges so far (lower-level + anchor)
    def addv():
        verts.append(1); tot.append(0); return len(verts)-1
    def adde(u,v,w):
        edges[(u,v)]=w; tot[u]+=abs(w); tot[v]+=abs(w)
    lower=[]  # all vertices of lower levels
    for i in range(N):
        # couplings from this level's switches to each lower vertex j: rho_j = 1 + tot[j] (snapshot)
        rho={j:1+tot[j] for j in lower}
        R=sum(rho.values())
        new=[]
        for p in range(k):
            a=addv(); al=addv(); b=addv(); bl=addv()
            new+= [a,al,b,bl]
            for j in lower:
                adde(a,j, rho[j]); adde(b,j,-rho[j])
            adde(a,al,R+1); adde(b,bl,R+1)
        lower+=new
    return len(verts),edges
if __name__=="__main__":
    N,k=int(sys.argv[1]),int(sys.argv[2])
    n,e=build(N,k)
    print(n,len(e))
    for (u,v),w in e.items(): print(u,v,w)
