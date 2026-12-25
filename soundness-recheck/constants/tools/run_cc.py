import hh,cc,sys,random
S=hh.S; o=hh.batch
def batch(srcs,threads='4',timeout=3000):
    import subprocess
    inp=''.join(f'{i}\t'+s.replace('\n','\\n')+'\n' for i,s in enumerate(srcs)); out={}
    r=subprocess.run([S+'/probe2',threads],input=inp,capture_output=True,text=True,timeout=timeout)
    for l in r.stdout.splitlines(): i,_,t=l.partition('\t'); out[int(i)]=t
    return [out.get(i,'MISSING') for i in range(len(srcs))]
hh.batch=batch
import a3,a5,a7,a8
def sel(C): return [c for c in C if all(t in cc.CT for t,_ in c[2].values())]
w=sys.argv[1]
if w=='t': X=sel(a3.C)[:40]
if w=='3': X=sel(a3.C)
if w=='5': X=sel(a5.C)
if w=='8': X=random.Random(3).sample(sel(a8.C),900)
if w=='7': a7.R.seed(77); X=sel([a7.case() for _ in range(int(sys.argv[2]))])
hh.main(X,progs=cc.progs,show=8,known=lambda P:False)
