import fc, subprocess, itertools, random
def run(N,cls):
    n,J,h,v=fc.build(N,cls); fc.write(n,J,h,v,"inst2.txt")
    out=subprocess.run(["./bfs","inst2.txt"],capture_output=True,text=True).stdout.split()
    return n,int(out[0]),int(out[1]),fc.unsat(N,cls)
allc=[[s1*1,s2*2,s3*3] for s1 in (1,-1) for s2 in (1,-1) for s3 in (1,-1)]
print("N=5 full unsat on vars 1-3:",run(5,allc))
allc2=[[s1*3,s2*4,s3*5] for s1 in (1,-1) for s2 in (1,-1) for s3 in (1,-1)]
print("N=5 full unsat on vars 3-5:",run(5,allc2))
print("N=5 one clause removed:",run(5,allc2[:-1]))
print("N=6 unsat via units+3-clauses:",run(6,[[1,2,3],[-1],[-2,4],[-4],[-3,5,6],[-5],[-6]]))
rng=random.Random(3); bad=0
for _ in range(12):
    m=rng.randint(6,9); cls=[]
    for _ in range(m):
        vs=rng.sample(range(1,6),3); cls.append([x if rng.random()<0.5 else -x for x in vs])
    n,f,c,u=run(5,cls); bad+= (f!=int(u)); print(n,f,c,u)
print("mismatches",bad)
