# batch runner over the probe binary
import h,sys,os,re,subprocess,collections
S='/tmp/claude-0/s/398687742438/scratchpad'
def batch(srcs,threads='4',timeout=3000):
    inp=''.join(f'{i}\t'+s.replace('\n','\\n')+'\n' for i,s in enumerate(srcs)); out={}
    r=subprocess.run([S+'/probe',threads],input=inp,capture_output=True,text=True,timeout=timeout)
    for l in r.stdout.splitlines():
        i,_,t=l.partition('\t'); out[int(i)]=t
    if len(out)!=len(srcs): print('MISSING',len(srcs)-len(out),r.stderr[-300:])
    return [out.get(i,'MISSING') for i in range(len(srcs))]
def strip(P): return re.sub(r'\(\((-?\d+) : int32\) as (\w+)\)|\((-?\d+) : (\w+)\)',lambda m:(m[1] or m[3])+':'+(m[2] or m[4]),P)
def main(cases,known=lambda P:False,chunk=400,progs=h.progs,show=0):
    n=proved=contra=0; ill={}; pan=0; groups=collections.OrderedDict()
    for at in range(0,len(cases),chunk):
        part=cases[at:at+chunk]; keys=[];srcs=[]
        for j,(pre,P,vs) in enumerate(part):
            for k,s in progs(pre,P,vs).items(): keys.append((j,k)); srcs.append(s)
        res=batch(srcs); by=collections.defaultdict(dict)
        for (j,k),t,s in zip(keys,res,srcs): by[j][k]=(t,s)
        for j,r in by.items():
            pre,P,vs=part[j]; n+=1
            pos=[k for k in r if k[-1]=='+' and r[k][0]=='OK']; neg=[k for k in r if k[-1]=='-' and r[k][0]=='OK']
            for k in r:
                if r[k][0][:5] in('PANIC','MISSI'): pan+=1; print(r[k][0],k,r[k][1].replace('\n',' ')[:400],flush=True)
            if pos or neg: proved+=1
            elif 'unproved' not in r and re.match(r'ERR \s*(syntax|type|contract) error|ERR .*(expected|unknown|not lower)',r['direct+'][0]): ill.setdefault(re.sub(r'[\d:]+','',P)[:60],(P,r['direct+'][0][:200]))
            if pos and neg:
                contra+=1
                if known(P): continue
                g=re.sub(r'-?\d+','#',strip(P)); groups.setdefault(g,[]).append(1)
                if len(groups[g])<=2: print('CONTRA',P,'|',' '.join(f'{k}:{t}={strip(c)}' for k,(t,c) in vs.items()),'|',pos,neg,flush=True)
        print('..',n,'proved',proved,'contra',contra,flush=True)
    for a in list(ill.values())[:show or 40]: print('ILL',a[0],'=>',a[1])
