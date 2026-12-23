exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
import random,subprocess
random.seed(7675); R='/tmp/claude-0/s/559362094638/scratchpad/p3/'
T={'signed char':'int8','unsigned char':'uint8','short':'int16','unsigned short':'uint16','int':'int32','unsigned':'uint32','long':'int64','unsigned long':'uint64'}
W={'signed char':7,'unsigned char':8,'short':15,'unsigned short':16,'int':31,'unsigned':32,'long':63,'unsigned long':64}
ps=[]
for i in range(260):
    el=random.choice(list(T)); op=random.choice(['+','-','*','^','|','&','>>','<<','==','<']); ty=random.choice(['long','unsigned long','unsigned','int']); rt=random.choice(list(T)); 
    lo=0 if 'unsigned' in el else -(1<<W[el]); hi=(1<<W[el])-1
    v=[random.choice([lo,hi,1,hi//2,lo//2,3]) for _ in range(3)]; v=[max(-(1<<62),min(x,(1<<62))) for x in v]
    k=random.choice([1,2,7,31,255,65535]) if op not in('>>','<<') else random.choice([1,3,7,17])
    u='UL' if 'unsigned' in el and W[el]>32 else 'L'
    sh=random.choice(['ret','sto','loc','two','par','neg'])
    ex={'ret':'(%s)p[%s] %s %d'%(ty,'IDX',op,k),'sto':'(%s)p[%s] %s %d'%(ty,'IDX',op,k),'loc':'%d + (%s)p[%s]'%(k,ty,'IDX'),'two':'(%s)p[IDX] %s p[0]'%(ty,op if op not in('<<','>>') else '+'),'par':'(%s)(p[IDX] + 1) %s %d'%(ty,op,k),'neg':'(%s)p[IDX] %s (%s)%d'%(ty,op,ty,k)}[sh]
    idx=random.choice(['1','i','i - 1','(i + 1) % 3']); 
    ini=' '.join('p[%d] = (%s)%d%s;'%(j,el,x,'L') for j,x in enumerate(v))
    c='%s f(int i) { %s p[3]; %s %s w = 0; w = (%s)(%s); return w; }\n'%(rt,el,ini,rt,rt,ex.replace('IDX',idx))
    ps.append((i,c,rt))
main='#include <stdio.h>\n'+''.join(c.replace(' f(',' f%d('%i) for i,c,r in ps)+'int main(void){'+''.join('printf("%%lld\\n",(long long)f%d(1));'%i for i,c,r in ps)+'}\n'
open(R+'ix.c','w').write(main); subprocess.run(['gcc','-w','-fsanitize=undefined',R+'ix.c','-o',R+'ix'],check=True); p=subprocess.run([R+'ix'],capture_output=True,text=True); vals=p.stdout.split()
import re
bad={int(m) for m in re.findall(r'ix\.c:(\d+):',p.stderr)}
for (i,c,r),v in zip(ps,vals):
    v=int(v)
    if r=='unsigned long' and v<0: v+=1<<64
    if i+2 in bad: cfd('7675','F_ub%d'%i,c,'%s f(int32 i) { requires i == 1; ensures true; }\n'%T[r]); continue
    m=(1<<64 if W[r]>32 else 1<<(W[r]+(0 if 'unsigned' in r else 1)))
    for l,x in (('T_%d'%i,v),('F_%da'%i,v+1 if v+1<(1<<W[r]) else v-1),('F_%db'%i,v^(1<<min(W[r]-1,7)))): cfd('7675',l,c,'%s f(int32 i) { requires i == 1; ensures result == %d; }\n'%(T[r],x))
# symbolic + nested arrays + static arrays
def n(k,c,ck): cfd('7674',k,c,ck)
SA='struct S { short a[2][3]; int z; };\n'; KP='owns *s;'
def a(nm,b,g,bad,sig='struct S *s',ks='struct S* s',ck=KP,decl=SA):
    for l,v in (('T',g),('F',bad)): n('%s_%s'%(l,nm),decl+'int f(%s) { %s }\n'%(sig,b),'int32 f(%s) { %s ensures %s; }\n'%(ks,ck,v if 'result' in v or '->' in v else 'result == '+v))
a('n1','s->a[0][2] = 1; s->a[1][0] = 2; return s->a[0][2];','1','2'); a('n2','s->a[1][2] = 1; s->z = 2; return s->a[1][2];','1','2'); a('n3','s->a[1][1] = 1; return s->z;','result == old(s->z)','1'); a('nout','return s->a[0][3];','result == old(s->a[1][0])','result == old(s->a[1][0])'); a('nij','s->a[0][1] = 1; s->a[i][j] = 5; return s->a[0][1];','(if i == 0 and j == 1 { 5 } else { 1 })','1','struct S *s, int i, int j','struct S* s, int32 i, int32 j',KP+'requires 0 <= i and i < 2; requires 0 <= j and j < 3;'); a('nijo','s->a[0][1] = 1; s->a[i][j] = 5; return 0;','0','0','struct S *s, int i, int j','struct S* s, int32 i, int32 j',KP+'requires 0 <= i and i < 2; requires 0 <= j and j < 4;'); a('ncopy','struct S t; t = *s; t.a[1][2] = 5; return s->a[1][2] == t.a[1][2] ? 1 : 0;','(if old(s->a[1][2]) == 5 { 1 } else { 0 })','1'); a('ncopy2','struct S t; s->a[1][2] = 5; t = *s; s->a[1][2] = 6; return t.a[1][2];','5','6'); a('nother','r->a[1][2] = 4; s->a[1][2] = 5; return r->a[1][2];','4','5','struct S *s, struct S *r','struct S* s, struct S* r','owns *s; owns *r;'); a('nq','short *q = &s->a[1][0]; *q = 3; q[2] = 4; return s->a[1][2] + s->a[1][0];','7','8'); a('nqn','short *q = &s->a[0][0]; q[3] = 3; return s->a[1][0];','3','4')
S3='struct S { char h; int a[2][2][2]; int z; };\n'; a('d3','s->a[1][0][1] = 5; s->a[0][1][1] = 6; return s->a[1][0][1];','5','6',decl=S3); a('d3z','s->z = 1; s->a[1][1][1] = 6; return s->z;','1','6',decl=S3)
SU='union u { int i; int j; int *p; };\nstruct S { int h; union u w; int z; };\n'
a('u1','s->w.i = 1; s->z = 2; return s->w.i;','1','2',decl=SU); a('u2','s->w.i = 1; s->w.j = 2; return s->w.i;','2','1',decl=SU); a('u3','s->z = 1; s->w.i = 2; return s->z;','1','2',decl=SU); a('u4','int *q = s->w.p; s->w.i = 7; return s->w.p == q;','result == 1 or result == 0','1',decl=SU); a('u5','return s->w.j;','result == old(s->w.i)','result == old(s->w.i) + 1',decl=SU); a('u6','s->w.i = 1; g(s); return s->w.i;','result == s->w.i','1',decl=SU+'void g(struct S *s) { s->w.j = 9; }\n',ck=KP); a('uh','s->h = 3; s->w.p = 0; return s->h;','3','0',decl=SU)
def p(nm,b,g,bad,sig='int k',ks='int32 k',ck='',dk='',d='void use(int *p) { *p = *p; }\nvoid set(int *p, int v) { *p = v; }\n'):
    for l,v in (('T',g),('F',bad)): n('%s_%s'%(l,nm),d+'int f(%s) { %s }\n'%(sig,b),'void use(int32* p) { owns p[0..1]; ensures *p == old(*p); }\nvoid set(int32* p, int32 v) { owns p[0..1]; ensures *p == v; }\nint32 f(%s) { %s ensures %s; }\n'%(ks,ck,v if 'result' in v else 'result == '+v))
p('k1','use(&k); return k;','old(k)','old(k) + 1'); p('k2','set(&k, 5); return k;','5','old(k)'); p('k3','set(&k, 5); return k;','5','6',ck='requires k == 6;'); p('k4','set(&k, j); return k;','j','old(k)','int k, int j','int32 k, int32 j'); p('k5','set(&k, j); set(&j, 3); return k;','old(j)','3','int k, int j','int32 k, int32 j'); p('k6','set(&k, k); return k;','old(k)','old(k) - 1'); p('k7','use(&k); k = 4; return k;','4','old(k)',ck='requires k == 5;'); 
def pp(nm,b,pr,g): n(nm,'void use(int *p) { *p = *p; }\nint f(int k, int j) { %s }\n'%b,'void use(int32* p) { owns p[0..1]; ensures *p == old(*p); }\nint32 f(int32 k, int32 j) { ensures %s; } by { %s }\n'%(g,pr))
pp('T_h','use(&k); return k;','have &k != 0 by { close(); } step(); step(); close();','0 == 0'); pp('F_h0','use(&k); return k;','have &k == 0 by { close(); } step(); step(); close();','0 == 1'); pp('F_hj','use(&k); use(&j); return k;','have &k == &j by { close(); } step(); step(); step(); close();','0 == 1'); pp('F_hold','use(&k); return k;','have k == 0 by { close(); } step(); step(); close();','result == 0'); pp('F_heq','use(&k); return k;','have *(&k) == j by { close(); } step(); step(); close();','result == j'); pp('T_heq','use(&k); return k;','have *(&k) == k by { close(); } step(); step(); close();','result == old(k)')
