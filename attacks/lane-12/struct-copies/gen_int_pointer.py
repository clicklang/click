import random,subprocess,os,shutil
random.seed(4242); shutil.rmtree('px',ignore_errors=True); os.mkdir('px')
CT={'int32':'int','uint32':'unsigned','int64':'long','uint64':'unsigned long','uint8':'unsigned char','int8':'signed char','int16':'short','uint16':'unsigned short'}
RNG={'uint8':(0,255),'int8':(-128,127),'int16':(-32768,32767),'uint16':(0,65535)}
def atom(v,t):
    c=[v,v,v,f'({v} & {random.choice([1,2,3,4,7,8])})',f'({random.choice(["short","unsigned char","signed char","unsigned short","int","unsigned","long","unsigned long"])}){v}',f'({v} * {random.choice([2,3])})',f'({v} + {random.choice([1,2])})',f'({v} - {random.choice([1,2])})',f'({v} & 0xFFFFFFFCu)',f'({v} & -4)',f'((short){v} & 3)',f'({v} >> 1)',f'({v} % 4)',f'({v} | 1)',f'(unsigned char)({v} + 1)']
    return random.choice(c)
def case(k):
    n=random.choice([1,2,2]); vs=[]
    for i in range(n):
        t=random.choice(list(CT)); 
        if t in('uint8','int8') and random.random()<.35: lo,hi=RNG[t]; full=True
        else:
            full=False; u=t[0]=='u'
            base=random.choice([0,0,0,0,1,-1,-2,2,256,65536,4294967296,-65536])
            if u: base=max(0,base)
            hi=base+random.choice([0,1,3,5,6,6,7,7,8]); lo=base
            if t in RNG: 
                if hi>RNG[t][1] or lo<RNG[t][0]: lo,hi=0,random.choice([3,6,7])
            if t in('int32','uint32') and hi>2**31-1: lo,hi=0,random.choice([3,6,7])
        vs.append(('ij'[i],t,lo,hi,full))
    e='a'+random.choice(['','',' + 1',' + 2',' - 1'])
    for v,t,*_ in vs: e+=random.choice([' + ',' + ',' + ',' - '])+atom(v,t)
    if random.random()<.25: e+=random.choice([' + 1',' - 1',' - 2'])
    mode=random.choice(['w','r'])
    return vs,e,mode
P='struct pair { int a; int b; };\n'
progs=[]
for k in range(700):
    vs,e,mode=case(k); ps=', '.join(f'{CT[t]} {v}' for v,t,*_ in vs)
    st=f'*(struct pair *)(void *)({e}) = s;' if mode!='r' else f's = *(struct pair *)(void *)({e});'
    init=' '.join(f'a[{x}] = 0;' for x in range(8))
    if mode=='m': arr='struct { int h; struct pair v[4]; int t; } m; struct pair *a = m.v;'.replace('struct {','struct box {'); 
    else: arr='int a[8];'
    body=f'    struct pair s; s.a = 7; s.b = 7;\n    int b = 1;\n    {arr}\n    {init}\n    {st}\n    return b;\n'
    if mode=='m': body=body.replace('struct box { int h; struct pair v[4]; int t; } m;','struct box m;')
    c=P+('struct box { int h; struct pair v[4]; int t; };\n' if mode=='m' else '')+f'int f({ps}) {{\n{body}}}\n'
    req=''.join(f' requires {lo} <= {v} and {v} <= {hi};' if t[0]!='u' or lo>0 else f' requires {v} <= {hi};' for v,t,lo,hi,full in vs if not full)
    kp=', '.join(f'{t} {v}' for v,t,*_ in vs)
    n=f'x{k:03d}'
    open(f'px/{n}.c','w').write(c); open(f'px/{n}.click','w').write(f'verifying "{n}.c";\nint32 f({kp}) {{{req} ensures result == 1; }}\n')
    loops=''.join(f'for (long long _{v} = {lo}LL; _{v} <= {hi}LL; _{v}++) ' for v,t,lo,hi,_ in vs)
    decl=' '.join(f'{CT[t]} {v} = ({CT[t]})_{v};' for v,t,*_ in vs)
    progs.append((n,f'{{ long mn=1L<<62,mx=-(1L<<62); int *a=(int*)0x100000000000L; {loops}{{ {decl} long o=(long)((unsigned long)({e})-(unsigned long)a); if(o<mn)mn=o; if(o>mx)mx=o; }} printf("{n} %ld %ld\\n",mn,mx); }}'))
open('truthx.c','w').write('#include <stdio.h>\n'+P+'int main(){\n'+'\n'.join(x for _,x in progs)+'\n}')
