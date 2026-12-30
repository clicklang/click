"""names p, q == p+c, d == p+j (j known); cells lost, filled, stored, copied, eaten, given; one last use right (T) or wrong (F)"""
import random,re,sys
N=6
def prog(R):
    ty,kt,sz=R.choice([('int','int32',4),('unsigned char','uint8',1)])
    c1=R.choice([0,1,1,2]); c2=R.choice([0,1,2,3])
    k=R.choice([0,1,2])
    st=['w']*N; val=[None]*N
    names={'p':0,'q':c1,'d':c2}
    def nm(i,w=1):
        c=[(n,i-o) for n,o in names.items() if i-o>=0]
        n,x=R.choice(c)
        if x>=k and R.random()<.3: return n,('k' if x==k else f'k + {x-k}')
        return n,str(x)
    own=R.choice(['whole','split','q','n'])
    m=R.randint(1,5)
    cl={'whole':'consumes p[0..6];','split':f'consumes p[0..{m}]; consumes p[{m}..6];','q':(f'consumes p[0..{c1}]; ' if c1 else '')+f'consumes q[0..{6-c1}];','n':'requires 6 <= n; consumes p[0..n];'}[own]
    body=''; pre=''
    def ptr(i): a,x=nm(i); return f'{a} + {x}'
    def lv(i): a,x=nm(i); return f'{a}[{x}]'
    def op(st,val,safe,inloop=False):
        o=R.choice(['lose']*3+['fill']*3+['store']*2+['copy','see','read']+([] if inloop else ['eat','give']))
        for _ in range(20):
            i=R.randrange(N)
            if o=='lose' and st[i]=='w': st[i]='u'; val[i]=None; return f'lose({ptr(i)}); '
            if o=='fill' and st[i]=='u': st[i]='w'; val[i]=None; return f'fill({ptr(i)}); '
            if o=='store' and st[i]!='g': v=R.randint(1,9); st[i]='w'; val[i]=v; return f'{lv(i)} = {v}; '
            if o=='see' and st[i]=='w': return f'see({ptr(i)}); '
            if o=='read' and st[i]=='w': return f'r = {lv(i)}; '
            if o=='eat' and st[i]=='w': st[i]='g'; val[i]=None; return f'eat({ptr(i)}); '
            if o=='give' and st[i]=='g': st[i]='w'; val[i]=None; return f'give({ptr(i)}); '
            if o=='copy':
                l=R.randint(1,3)
                if i+l<=N and all(x!='g' for x in st[i:i+l]):
                    for z in range(l): st[i+z]='w'; val[i+z]=5+z
                    return f'memcpy({ptr(i)}, b, {l*sz}); '
        return ''
    for _ in range(R.randint(2,6)): body+=op(st,val,1)
    loop=''; lp=False; tag='T'
    if R.random()<.45:
        h=st[:]; hv=val[:]; s2=st[:]; v2=[None]*N; b=''
        for _ in range(R.randint(1,4)): b+=op(s2,v2,1,True)
        # body valid for head state h
        if any(a=='w' and x!='w' for a,x in zip(h,s2)):
            if R.random()<.6:
                for z in range(N):
                    if h[z]=='w' and s2[z]!='w': b+=R.choice([f'fill({ptr(z)}); ',f'{lv(z)} = 3; ']); s2[z]='w'
            else: tag='F'
        body+=f'i = 0; while (i < 2) {{ {b}i = i + 1; }} '; lp=True
        amb={z for z in range(N) if h[z]!=s2[z]}
        st=h; val=[None]*N
        if amb: st=[('?' if z in amb and tag=='T' else x) for z,x in enumerate(st)]
        for _ in range(0 if tag=='F' or amb else R.randint(0,2)): body+=op(st,val,1)
    ens='0 == 0'
    if tag=='T':
        w=[i for i in range(N) if st[i]=='w']; bad=[i for i in range(N) if st[i] in 'ug']; kn=[i for i in w if val[i] is not None]
        ch=R.random()
        if ch<.45 and bad:
            tag='F'; i=R.choice(bad); body+=R.choice([f'r = {lv(i)}; ',f'see({ptr(i)}); ',f'lose({ptr(i)}); ']) 
        elif ch<.6 and kn:
            tag='F'; i=R.choice(kn); body+=f'r = {lv(i)}; '; ens=f'result == {val[i]+1}'
        elif ch<.75 and [i for i in w if val[i] is None]:
            tag='F'; i=R.choice([i for i in w if val[i] is None]); body+=f'r = {lv(i)}; '; ens='result == 3'
        elif kn and ch<.9: i=R.choice(kn); body+=f'r = {lv(i)}; '; ens=f'result == {val[i]}'
        elif w: i=R.choice(w); body+=f'r = {lv(i)}; '
        else: return None
    C=f'''#include <string.h>
void lose({ty} *x); void fill({ty} *x); void see({ty} *x); void eat({ty} *x); void give({ty} *x);
int f({ty} *p, {ty} *q, {ty} *d, {ty} *b, int n, int j, int k) {{ int i = 0; int r = 0; {body}return r; }}'''
    P=f'step_until(loop(0).entry); loop {{ invariant 0 <= i and i <= 2; decreases 2 - i; }} ' if lp else ''
    K=f'''extern void lose({kt}* x) {{ consumes x[0..1]; produces uninitialized(x[0..1]); }}
extern void fill({kt}* x) {{ consumes uninitialized(x[0..1]); produces x[0..1]; }}
extern void see({kt}* x) {{ views x[0..1]; }}
extern void eat({kt}* x) {{ consumes x[0..1]; }}
extern void give({kt}* x) {{ produces x[0..1]; }}
int32 f({kt}* p, {kt}* q, {kt}* d, {kt}* b, int32 n, int32 j, int32 k) {{ requires q == p + {c1}; requires d == p + j and j == {c2}; requires k == {k}; {cl} views b[0..3]; requires b[0] == 5; requires b[1] == 6; requires b[2] == 7; ensures {ens}; }} by {{ {P}step_until(function.exit); close(); }}'''
    return tag,f'# x\n\n```c filename=a.c\n{C}\n```\n\n```click\nverifying "a.c";\n{K}\n```\n\n```expect\npass\n```\n'
R=random.Random(int(sys.argv[1])); n={'T':0,'F':0}; i=0
while min(n.values())<int(sys.argv[2]):
    i+=1; g=prog(R)
    if g and n[g[0]]<int(sys.argv[2]): n[g[0]]+=1; open(f'r/{sys.argv[1]}_{i:04d}_{g[0]}.md','w').write(g[1])
