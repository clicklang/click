import random,sys,glob,os
N=8
# name: n, produce list (lo,hi,init), keeps values?, takes uninit
E={'id3':(3,[(0,1,1),(1,3,1)],0,0),'id2':(2,[(0,2,1)],0,0),'un2':(2,[(0,2,0)],0,0),'un3':(3,[(0,3,0)],0,0),'tail':(3,[(0,2,1),(2,3,0)],0,0),'head':(3,[(0,1,0),(1,3,1)],0,0),
   'lose':(3,[(0,2,1)],0,0),'loseh':(3,[(1,3,1)],0,0),'mid':(3,[(0,1,1),(2,3,1)],0,0),'split':(4,[(0,2,1),(2,4,1)],0,0),'keep2':(2,[(0,2,1)],1,0),'keep3':(3,[(0,2,1),(2,3,1)],1,0),
   'fill2':(2,[(0,2,1)],0,1),'own3':(3,None,0,0),'eat1':(1,[],0,0),'kun':(3,[(0,1,1),(1,3,0)],1,0)}
def decl(k):
    n,pr,keep,un=E[k]; rng=lambda l,h,i:(f'p[{l}..{h}]' if i else f'uninitialized(p[{l}..{h}])')
    c=f'extern void {k}(int32* p) {{ '
    if pr is None or (pr==[(0,n,1)] and not un): c+=f'owns p[0..{n}]; '+''.join(f'ensures p[{i}] == old(p[{i}]); ' for i in range(n) if keep)
    else:
        c+=f'consumes {rng(0,n,not un)}; '+''.join(f'produces {rng(*x)}; ' for x in pr)
        if keep: c+=''.join(f'ensures p[{i}] == old(p[{i}]); ' for l,h,i0 in pr if i0 for i in range(l,h))
    return f'void {k}(int *p);\n',c+'}\n'
VAR={'gid':('int i, int j','requires i < j; consumes c[i..j]; produces c[i..j];'),'gun':('int i, int j','requires i < j; consumes c[i..j]; produces uninitialized(c[i..j]);')}
def gen(R,i):
    st=[(1,1,('o',x)) for x in range(N)]; ok=True; fresh=[0]; body='';
    d=R.choice([0,1,2,3]) if R.random()<.6 else None  # d == a + off
    used=set(); nst=0
    for _ in range(R.randint(1,5)):
        q=R.random()
        if q<.2:
            x=R.randrange(N)
            if not st[x][0] and R.random()<.85: continue
            nst+=1; nm,o=('a',0) if d is None or x<d or R.random()<.5 else ('d',d)
            body+=f'{nm}[{x-o}] = {nst+40}; '; ok&=bool(st[x][0]); st[x]=(st[x][0],1,('c',nst+40))
        else:
            for _ in range(8):
                k=R.choice(list(E)); n,pr,keep,un=E[k]; x=R.randint(0,N-n)
                good=all(st[y][0] and (st[y][1] or un) for y in range(x,x+n))
                if good or R.random()<.03: break
            else: continue
            ok&=good; used.add(k); nm,o=('a',0) if d is None or x<d or R.random()<.5 else ('d',d)
            body+=f'{k}({nm} + {x-o}); ' if x-o else f'{k}({nm}); '
            new=[(0,0,None)]*n
            for l,h,i0 in ([(0,n,1)] if pr is None else pr):
                for y in range(l,h):
                    fresh[0]+=1; new[y]=(1,i0,st[x+y][2] if keep and i0 else ('f',fresh[0]))
            st[x:x+n]=new
    req='';ens='0 == 0';prm='';kp='';cl=f'consumes a[0..{N}]; '
    m=R.choice(['read','read','var','var','val','val','whole','sub','lend','store'])
    y=R.randrange(N); nm,o=('a',0) if d is None or y<d or R.random()<.5 else ('d',d)
    if m=='read': fin=f'return {nm}[{y-o}];'; ok&=bool(st[y][0] and st[y][1])
    elif m=='store': fin=f'{nm}[{y-o}] = 1; return 0;'; ok&=bool(st[y][0])
    elif m=='var':
        lo=R.randrange(N); hi=min(N-1,lo+R.randint(0,3)); prm=', int k'; kp=', int32 k'; req=f'requires {lo} <= k and k <= {hi}; '; fin='return a[k];'
        ok&=all(st[z][0] and st[z][1] for z in range(lo,hi+1))
    elif m=='val':
        fin=f'return {nm}[{y-o}];'; ok&=bool(st[y][0] and st[y][1]); t=st[y][2]
        if t and t[0]=='c' and R.random()<.7: ens=f'result == {t[1]}'
        else: ens=f'result == old(a[{y}])'; ok&=t==('o',y)
    elif m=='whole': fin='return 0;'; cl=f'owns a[0..{N}]; '; ok&=all(z[0] and z[1] for z in st)
    elif m=='sub':
        l=R.randrange(N-1); h=R.randint(l+1,N); fin='return 0;'; cl+=f'produces a[{l}..{h}]; '; ok&=all(z[0] and z[1] for z in st[l:h])
    elif m=='lend':
        l=R.randint(0,N-4); fin=f'look4(a + {l}); return 0;'; ok&=all(z[0] and z[1] for z in st[l:l+4]); used.add('look4')
    cd=kd=''
    for k in sorted(used):
        if k=='look4': cd+='void look4(int *p);\n'; kd+='extern void look4(int32* p) { views p[0..4]; }\n'
        else: x=decl(k); cd+=x[0]; kd+=x[1]
    if d is not None: prm+=', int *d'; kp+=', int32* d'; req+=f'requires d == a + {d}; '
    return ok,f'# x\n\n```c filename=a.c\n{cd}int f(int *a{prm}) {{ {body}{fin} }}\n```\n\n```click\nverifying "a.c";\n{kd}int32 f(int32* a{kp}) {{ {req}{cl}ensures {ens}; }}\n```\n\n```expect\npass\n```\n'
if __name__=='__main__':
    R=random.Random(int(sys.argv[1])); T=F=i=0; nt,nf=int(sys.argv[2]),int(sys.argv[3])
    while T<nt or F<nf:
        i+=1; ok,s=gen(R,i)
        if ok and T<nt: T+=1
        elif not ok and F<nf: F+=1
        else: continue
        open(f'p/{sys.argv[1]}_{i:05d}_{"T" if ok else "F"}.md','w').write(s)
