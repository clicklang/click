import re,subprocess,sys,collections,itertools
from concurrent.futures import ThreadPoolExecutor as X
S='./'  # directory of the click-NAME builds given as argument 1
H='void un(unsigned char *x); void wr(unsigned char *x); int coin(void); void cpy(unsigned char *d, const unsigned char *s);\n'
EX='extern void un(uint8* x) { consumes x[0..1]; produces uninitialized(x[0..1]); }\nextern void wr(uint8* x) { consumes uninitialized(x[0..1]); produces x[0..1]; }\nextern int32 coin() { ensures 0 == 0; }\n'
P=[]
SH={}
u='unsigned char '
for own,on in (('owns p[0..4];','w'),('owns p[0..2]; owns p[2..4];','s'),('requires 4 <= n; owns p[0..n];','n')):
  for vn,(xs,xk,rq,ptr) in {'p':('','','','p'),'q':(', '+u+'*q',', uint8* q','requires q == p;','q'),'r':(', '+u+'*q',', uint8* q','requires p == q;','q'),'k':(', '+u+'*q',', uint8* q','requires q == p + 1;','q')}.items():
    SH[on+vn]=(u+'*p'+xs+', int n','uint8* p'+xk+', int32 n',own+rq,ptr)
def add(n,t,sh,body,inv,post,pre=''): P.append((n,t,*SH[sh][:3],body,inv,post,pre))
for sh,(sig,ks,cl,x) in SH.items():
  for on,(o,cells) in {'2':(f'owns {x}[0..2];',(0,1)),'11':(f'owns {x}[0..1]; owns {x}[1..2];',(0,1)),'1':(f'owns {x}[0..1];',(0,)),'0':('',(0,1))}.items():
    if sh[0]=='s' and x=='q' and sh[1]=='k' and on in('2',): pass
    for k in cells:
      U,W,R=f'un({x} + {k});',f'wr({x} + {k});',f'r = {x}[{k}];'
      for post,pn in (('return p[0] + p[1] + p[2] + p[3];','rd'),(f'return {x}[{k}];','rx'),('return r;','no')):
        if pn=='no' and on!='0': pass
        for bn,t,b in (('ru',0,R+U),('cu',0,f'if (i == 1) {{ {U} }}'),('uw',1,U+W),('uwr',1,U+W+R),('rd',1,R),('nest',0,f'int j = 0; while (j < 2) {{ {U} {W} j = j + 1; }} {U}')):
          if bn=='nest': continue
          add(f'{sh}_{on}_{k}_{bn}_{pn}',t,sh,b,o,post)
        add(f'{sh}_{on}_{k}_rdP_{pn}',0,sh,R,o,post,U); add(f'{sh}_{on}_{k}_wrP_{pn}',1,sh,W+U,o,W+post,U); add(f'{sh}_{on}_{k}_wrPx_{pn}',int(pn=='no'),sh,W+U,o,post,U)
def run(p):
    n,t,sig,ks,cl,body,inv,post,pre=p; r=[]
    c=f'int f({sig}) {{ int i = 0; int r = 0; {pre}while (i < 3) {{ {body} i = i + 1; }} {post} }}'
    f=n+'.md'; open(f,'w').write(f'# x\n\n```c filename=a.c\n{H}{c}\n```\n\n```click\nverifying "a.c";\n{EX}int32 f({ks}) {{ {cl} ensures 0 == 0; }} by {{ step_until(loop(0).entry); loop {{ {inv} invariant 0 <= i and i <= 3; decreases 3 - i; }} step_until(function.exit); close(); }}\n```\n\n```expect\npass\n```\n')
    for b in sys.argv[1].split(','):
        q=subprocess.run([S+'click-'+b,'verify',f],capture_output=True,text=True); r.append('OK' if q.returncode==0 else re.sub(r'\S*\.md\S*|tactic \d+|@\S+|path \d','',' '.join((q.stderr+q.stdout).split()))[:150])
    return n,t,r
d=collections.OrderedDict()
Q=[p for p in P if re.search(sys.argv[2] if len(sys.argv)>2 else '',p[0])]
with X(3) as x:
  for n,t,r in x.map(run,Q): d.setdefault((t,*r),[]).append(n)
for k,v in d.items(): print('TRUE ' if k[0] else 'false',' | '.join(k[1:]),'\n    ',*v)
