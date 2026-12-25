import random,sys,os,subprocess,shutil,collections
from concurrent.futures import ThreadPoolExecutor
S='/tmp/claude-0/s/903011107702/scratchpad/'
v=sys.argv[1]; lo=int(sys.argv[2]); hi=int(sys.argv[3]); SYM=os.environ.get('SYM')
PRE='#include <stdlib.h>\nstruct s { int x; int z[4]; int w; };\nstruct s g; int ga[4];\n'
def callee(r):
    """returns dict: params, clauses [(mode,param,member,lo,hi)], C text, click text"""
    ps=['p','q']+(['o'] if r.random()<.3 else [])
    n=r.random()<.5; usek=r.random()<.25; gl=r.choice([None,None,'ga','g'])
    cl=[];cells={}
    def add(mode,par,mem,l,h,k):
        cl.append((mode,par,mem,l,h,k))
        for i in range(l,h):
            key=(par,mem,i)
            e={'z':f'{par}->z','x':f'{par}->x','w':f'{par}->w',None:par,'gz':'g.z','gx':'g.x','gw':'g.w'}[mem]
            if mem in('z',None,'gz'): e+=f'[{("k + "+str(i)) if k else i}]'
            if cells.get(key,('',''))[1] in('owns',): continue
            cells[key]=(e,mode)
    for p in ps:
        k=usek and r.random()<.6
        for _ in range(2 if not k and r.random()<.2 else 1):
            for _u in range(9):
                l=r.choice([0,0,0,1,2]); h=l+r.choice([0,1,1,2,2,3])
                if not any(c[1]==p and l<c[4] and c[3]<h for c in cl) or r.random()<.03: break
            add(r.choice(['owns']*4+['views']*4+['un']),p,None,l,h,k)
    if n:
        for mem in r.sample(['x','z','w'],r.choice([1,1,2,3])):
            l,h=(0,1)
            if mem=='z': l=r.randrange(3); h=r.randrange(l,5)
            add(r.choice(['owns']*4+['views']*4+['un']),'n',mem,l,h,mem=='z' and usek and r.random()<.3 and h<4)
    if gl=='ga': l=r.randrange(3); add(r.choice(['owns','views']),'ga',None,l,l+1,False)
    if gl=='g': m=r.choice(['gx','gz','gw']); l=r.randrange(4) if m=='gz' else 0; add(r.choice(['owns','views']),'g',m,l,l+1,False)
    return ps,n,usek,cl,cells
def text(r,ps,n,usek,cl,cells,name):
    st={};b=[]
    W=[k for k,c in cells.items() if c[1]!='views']; A=list(cells)
    un=[k for k in W if cells[k][1]=='un']
    for k in A: st[k]=f'old({cells[k][0]})'
    for k in un:
        x=str(r.randrange(10,99)); st[k]=x; b.append(f'{cells[k][0]} = {x};')
    for _ in range(r.randrange(1,5)):
        if not W: break
        t=r.choice(W)
        if r.random()<.5: x=str(r.randrange(10,99)); st[t]=x; b.append(f'{cells[t][0]} = {x};')
        else: s=r.choice(A); st[t]=st[s]; b.append(f'{cells[t][0]} = {cells[s][0]};')
    if A and r.random()<.85:
        s=r.choice(A); res=st[s]; ret=f'return {cells[s][0]};'
        if W and r.random()<.4:
            t=r.choice(W); x=str(r.randrange(10,99)); b.append(f'int y = {cells[s][0]}; {cells[t][0]} = {x};'); st[t]=x; ret='return y;'
    else: res='0'; ret='return 0;'
    par=[f'int *{p}' for p in ps]+(['struct s *n'] if n else [])+(['int k'] if usek else [])
    C=f'int {name}({", ".join(par)}) {{ {" ".join(b)} {ret} }}\n'
    cs=[]
    if usek: cs+=['requires 0 <= k;','requires k <= 2;']
    for mode,p,m,l,h,k in cl:
        nm={'z':f'{p}->z','x':f'{p}->x','w':f'{p}->w',None:p,'gz':'g.z','gx':'g.x','gw':'g.w'}[m]
        if m in('z',None,'gz'): nm+=f'[k + {l}..k + {h}]' if k else f'[{l}..{h}]'
        cs.append(f'views {nm};' if mode=='views' else f'owns {nm};' if mode=='owns' else f'owns uninitialized({nm});')
    for c in W:
        if r.random()<.6: cs.append(f'ensures {cells[c][0]} == {st[c]};')
    cs.append(f'ensures result == {res};')
    K=f'int32 {name}({", ".join(x.replace("int ","int32 ",1) if not x.startswith("struct") else x for x in par).replace("int32 *","int32* ").replace("struct s *","struct s* ")}) {{ {" ".join(cs)} }}\n'
    return C,K
# places: object -> (member,len) with C expr
def places(ob):
    if ob in('a','c','g','m'):
        d='->' if ob=='m' else '.'
        o=[(ob,1,1,0,f'&{ob}{d}x'),(ob,6,1,0,f'&{ob}{d}w')]
        for i in range(5): o.append((ob,2,4,i,r'%s%sz + %d'%(ob,d,i) if i%2 else f'&{ob}{d}z[{i}]'))
        return o
    L=4 if ob=='ga' else 5
    return [(ob,0,L,i,f'{ob} + {i}' if i else ob) for i in range(L+1)]
RELS=[('i < j',lambda i,j:i<j),('i != j',lambda i,j:i!=j),('i + 1 < j',lambda i,j:i+1<j),('j < i',lambda i,j:j<i),('i == j',lambda i,j:i==j),('i <= j',lambda i,j:i<=j),('i + j == 3',lambda i,j:i+j==3),('0 <= i',lambda i,j:True)]
def splaces(ob):
    d='->' if ob=='m' else '.'
    base,L=(f'{ob}{d}z',4) if ob in('a','c','g','m') else (ob,4 if ob=='ga' else 5)
    ms=2 if ob in('a','c','g','m') else 0
    return [(ob,ms,L,(a,b,c),e%base) for a,b,c,e in [(1,0,0,'%s + i'),(0,1,0,'%s + j'),(1,0,0,'%s + i'),(0,1,0,'%s + j'),(1,0,1,'%s + (i + 1)'),(1,0,1,'(%s + i) + 1'),(0,1,1,'%s + (j + 1)'),(0,1,-1,'%s + (j - 1)'),(0,-1,3,'%s + (3 - j)')]]
def off_(o,e): return o if isinstance(o,int) else o[0]*e[0]+o[1]*e[1]+o[2]
def gen(seed):
    r=random.Random(seed); hs=[];C=PRE;K=''
    for i in range(r.choice([1,1,1,2])):
        h=callee(r); c,k=text(r,*h,f'h{i}'); hs.append(h);C+=c;K+=k
    obs=r.sample(['a','b','t','m','g','ga','c'],r.choice([1,1,2,2,3]))
    A,B=r.randrange(1,5),r.randrange(1,5); rel=r.choice(RELS)
    envs=[(i,j) for i in range(A+1) for j in range(B+1) if rel[1](i,j)] if SYM else [(0,0)]
    if not envs: rel=RELS[-1]; envs=[(i,j) for i in range(A+1) for j in range(B+1)]
    pre=f'requires 0 <= i; requires i <= {A}; requires 0 <= j; requires j <= {B}; requires {rel[0]};' if SYM else ''
    legal=True;why=''; calls=''; soft=False
    for j in range(r.choice([1,1,2])):
        hi_=r.randrange(len(hs)); ps,n,usek,cl,cells=hs[hi_]; args={};al=[]
        kv=r.randrange(3)
        for p in ps:
            
            for _t in range(12):
                _o=r.choice(obs); pl=r.choice(splaces(_o) if SYM and r.random()<.65 else places(_o))
                need=[(l+kv,h+kv) if k else (l,h) for mode,q_,m,l,h,k in cl if q_==p]
                if all(off_(pl[3],e)+b<=pl[2] and off_(pl[3],e)+a>=0 and 0<=off_(pl[3],e)<=pl[2] for a,b in need for e in envs) or r.random()<.02: break
            args[p]=pl
            if r.random()<.25: calls+=f' int *u{j}{p} = {pl[4]};'; al.append(f'u{j}{p}')
            else: al.append(pl[4])
        if n:
            so=[x for x in obs if x in('a','c','g','m')] or ['g']; so=r.choice(so); al.append(so if so=='m' else '&'+so); args['n']=so
        if usek: al.append(str(kv))
        for e in envs:
            foot=[]
            for mode,p,m,l,h,k in cl:
                l2,h2=(l+kv,h+kv) if k else (l,h)
                if p=='g': ob,base,L,off='g',{'gx':0,'gz':1,'gw':5}[m],{'gz':4}.get(m,1),0
                elif p=='ga': ob,base,L,off='ga',0,4,0
                elif p=='n': ob,base,L,off=args['n'],{'x':0,'z':1,'w':5}[m],{'z':4}.get(m,1),0
                else:
                    ob,ms,L,off,_=args[p]; off=off_(off,e); base={0:0,1:0,2:1,6:5}[ms]
                if off<0 or off>L: legal=False; why='oob'
                elif off+h2>L or off+l2>L:
                    if l2==h2: soft=True
                    else: legal=False; why='oob'
                foot.append((mode,{(ob,base+off+i) for i in range(l2,h2)}))
            for x in range(len(foot)):
                for y in range(x):
                    if foot[x][1]&foot[y][1] and not foot[x][0]==foot[y][0]=='views': legal=False; why=why or 'overlap'
        calls+=f' int r{j} = h{hi_}({", ".join(al)});'
    init=''
    for q,ob in enumerate(['a','c','g','m']):
        d='->' if ob=='m' else '.'
        if ob in obs or ob=='g': init+=f' {ob}{d}x = {q*10+100};'+''.join(f' {ob}{d}z[{i}] = {q*10+101+i};' for i in range(4))+f' {ob}{d}w = {q*10+105};'
    for q,ob in enumerate(['b','t','ga']):
        if ob in obs or ob=='ga': init+=''.join(f' {ob}[{i}] = {q*10+200+i};' for i in range(4 if ob=='ga' else 5))
    dec=(' struct s a;' if 'a' in obs else '')+(' struct s c;' if 'c' in obs else '')+(' int b[5];' if 'b' in obs else '')
    if 'm' in obs: dec+=' struct s *m = malloc(sizeof(struct s)); if (m == 0) { return VAL; }'
    ob=r.choice(obs); pl=r.choice([p for p in places(ob) if p[3]<p[2]])
    ret='r0' if r.random()<.35 else f'*({pl[4]})'
    fin=' free(m);' if 'm' in obs else ''
    F=f'int f(int *t, int i, int j) {{{dec}{init}{calls} int v = {ret};{fin} return v; }}\n'
    return C+F,K,legal,soft,why,pre,envs
def one(seed):
    src,k,legal,soft,why,pre,envs=gen(seed); d=f'{S}w/pc/{v}/{seed}'; shutil.rmtree(d,ignore_errors=True); os.makedirs(d)
    val=0; ub=''; vals=[0]
    if legal:
        open(d+'/m.c','w').write('#include <stdio.h>\n#define VAL 0\n'+src+'int main(void){int t[5];'+''.join(f'printf("%d ",f(t,{i},{j}));' for i,j in envs)+'}\n')
        subprocess.run(['gcc','-w','-O0','-fsanitize=address,undefined','-fno-sanitize-recover','-o',d+'/m',d+'/m.c'],check=True)
        e=subprocess.run([d+'/m'],capture_output=True,text=True); os.unlink(d+'/m')
        if e.returncode: return seed,'ub',why,'',e.stderr
        vals=sorted(set(map(int,e.stdout.split()))); val=vals[0]
    def ask(tag,ens):
        sub=src.replace('VAL',str(val)) ; open(f'{d}/t.c','w').write(sub)
        open(f'{d}/{tag}.click','w').write(f'verifying "t.c";\n{k}int32 f(int32* t, int32 i, int32 j) {{ {pre} owns t[0..5]; owns g; owns ga[0..4]; {ens} }}\n')
        try: p=subprocess.run([S+'click-'+v,'verify',f'{tag}.click'],cwd=d,capture_output=True,text=True,timeout=60); return p.returncode,p.stdout+p.stderr
        except subprocess.TimeoutExpired: return 'TO',''
    open(f'{d}/t.c','w').write(src.replace('VAL',str(val)))
    import re
    for _t in range(7):
        open(d+'/h.click','w').write(f'verifying "t.c";\n{k}')
        p=subprocess.run([S+'click-'+v,'verify','h.click'],cwd=d,capture_output=True,text=True)
        m=re.search(r'`(ensures .*?)` failed for `h.click:(\d+)',p.stdout+p.stderr)
        if not p.returncode or not m: break
        ls=k.split('\n'); i=int(m[2])-2; norm=lambda x:re.sub(r'[()]','',x).replace('g->','g.')
        parts=ls[i].split('; '); keep=[x for x in parts if norm(x)!=norm(m[1])]
        if len(keep)==len(parts): break
        ls[i]='; '.join(keep) if keep[-1].endswith('}') else '; '.join(keep)+'; }'
        k='\n'.join(ls)
    if p.returncode: return seed,'callee',why,p.returncode,p.stdout+p.stderr
    if not legal:
        a=ask('i',''); return seed,'BAD illegal '+why if a[0]==0 else 'illegal-'+why,why,a[0],a[1]
    t=ask('t','ensures '+' or '.join(f'result == {x}' for x in vals)+';'); f=next((q for q in (ask(f'f{x}',f'ensures result != {x};') for x in vals[:4]) if q[0]==0),(1,''))
    return seed,'BAD value' if f[0]==0 else ('soft' if soft else 'legal'),why,t[0],t[1]
if __name__=='__main__':
    cnt=collections.Counter(); w=collections.Counter(); ex1={}
    with ThreadPoolExecutor(int(os.environ.get('J','3'))) as ex:
        for s,st,y,t,o in ex.map(one,range(lo,hi)):
            cnt[(st,t)]+=1
            if st[:3]=='BAD': print('!!!',s,st,flush=True)
            if t!=0 or st=='ub':
                import re
                L=[x.strip() for x in o.splitlines()]; m=st+' | '+re.sub(r'\d+','#',' / '.join(L[:1]+L[2:4]))[:170]; w[m]+=1; ex1.setdefault(m,s)
            if t=='TO': print('timeout',s,flush=True)
    for a in sorted(cnt.items(),key=str): print(a)
    for m,n in w.most_common(int(os.environ.get('M','25'))): print(n,ex1[m],m)
