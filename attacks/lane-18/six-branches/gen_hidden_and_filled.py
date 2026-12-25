import os,glob
for f in glob.glob('*.click')+glob.glob('*.c'): os.remove(f)
PRE_C='''int s; int g2; unsigned char ga[16];
void mess(int *d); void fillb(unsigned char *q, int a, int b); void messb(unsigned char *q, int a, int b);
int rdb(unsigned char *q, int a, int b); int rdi(int *q); void take(void); void give(void); void touch(void); void look(void); void lookp(unsigned char *q); void lookb(unsigned char *q); void swp(void);
'''
PRE_K='''extern void mess(int32* d) { consumes *d; produces uninitialized(*d); }
extern void fillb(uint8* q, int32 a, int32 b) { requires a <= b; consumes uninitialized(q[a..b]); produces q[a..b]; }
extern void messb(uint8* q, int32 a, int32 b) { requires a <= b; consumes q[a..b]; produces uninitialized(q[a..b]); }
extern int32 rdb(uint8* q, int32 a, int32 b) { requires a <= b; views q[a..b]; }
extern int32 rdi(int32* q) { views *q; }
resource lb(p: uint8*) { owns p[0..1]; }
resource li(p: int32*) { owns *p; }
resource cb(k: int32) { let q: uint8* where 0 == 0; owns lb(q); }
resource hi(k: int32) { let q: int32* where 0 == 0; owns li(q); }
'''
def P(n,args,cargs,body,cl,by,ret='0',k=''):
    # by: string with @F@ replaced; F version flips
    for v,(c,b,p,q) in body.items():
        open(f'{n}_{v}.c','w').write(PRE_C+f'int f({cargs}) {{ {c} }}\n')
        open(f'{n}_{v}.click','w').write(f'verifying "{n}_{v}.c" as file;\n{PRE_K}{k}int32 f({args}) {{ {q or cl} }} by {{ {b.replace('@','file::ga' if 'ga[' in c or 'file::ga' in (q or cl) else 'buf')} step_until(function.exit); close(); }}\n')
A='uint8* buf, int32 n, int32 i'; CA='unsigned char *buf, int n, int i'
RQ='requires 1 <= n and n <= 8; requires 0 <= i and i < n; '
own='consumes uninitialized(buf[0..n]); '
S1='step(); '

W=RQ+'consumes buf[0..n];'
ts='takes(); '
xk='extern void swp() { owns cb(0); }\nextern void touch() { owns cb(0); }\nextern void look() { views cb(0); }\nextern void take() { consumes cb(0); }\nextern void give() { produces cb(0); }\n'
FC='fold(lb(@)); fold(cb(0)); '; UC='let { q: z } = unfold(cb(0)); unfold(lb(z)); '
P('fold_filled',A,CA,{
 'T':('fillb(buf, 0, n); return 0;',S1+FC+UC,'',None),
 'T2':('fillb(buf, 0, n); return buf[i];',S1,'',None),
 'F':('messb(buf, 0, n); return 0;',S1+FC+UC,'',W),
 'G':('messb(buf, 0, n); return buf[0];',S1,'',W)},RQ+own,'')
two='requires 2 <= n and n <= 8; requires 1 <= i and i < n; consumes buf[0..n]; '
P('role',A,CA,{
 'T':('messb(buf, 1, n); return 0;',S1+FC+UC,'',None),
 'T2':('messb(buf, i, n); return buf[0];',S1,'',None),
 'F':('messb(buf, 1, n); return buf[1];',S1+FC+UC,'',None),
 'G':('messb(buf, 1, n); return rdb(buf, 0, 2);',S1+FC+UC,'',None),
 'H':('messb(buf, 1, n); return rdb(buf, 0, i + 1);',S1+FC+UC,'',None)},two,'',k=xk)
P('moved',A,CA,{
 'T':('messb(buf, 1, n); swp(); return 0;',S1+FC+S1+UC,'',None),
 'F':('messb(buf, 1, n); swp(); return buf[0];',S1+FC+S1+UC,'',None),
 'G':('messb(buf, 1, n); swp(); return rdb(buf, 0, 1);',S1+FC+S1+UC,'',None),
 'H':('messb(buf, 1, n); take(); return buf[0];',S1+FC+S1,'',None)},two,'',k=xk)
P('backfill',A,CA,{
 'T':('take(); messb(buf, 1, n); fillb(buf, 1, n); return buf[i];',FC+S1+S1+S1,'',None),
 'F':('take(); give(); messb(buf, 1, n); fillb(buf, 1, n); return buf[0];',FC+S1*4+UC,'',None),
 'G':('take(); give(); return rdb(buf, 0, n);',FC+S1*2+UC,'',None),
 'H':('messb(buf, 1, n); take(); give(); return rdb(buf, 0, i);',S1+FC+S1*2+UC,'',None)},two,'',k=xk)
gk='extern void take() { consumes hi(0); }\nextern void give() { produces hi(0); }\nextern void touch() { owns hi(0); }\nextern void swp() { owns hi(0); }\n'
gc='consumes file::s; '
FH='fold(li(&file::s)); fold(hi(0)); '; UH='let { q: z } = unfold(hi(0)); unfold(li(z)); '
P('glob',A,CA,{
 'T':('take(); give(); return 0;',FH+S1*2+UH,'',None),
 'T2':('return s;',FH+UH,'',None),
 'F':('take(); return s;',FH+S1,'',None),
 'G':('take(); give(); return s;',FH+S1*2+UH,'',None),
 'H':('touch(); return s;',FH+S1+UH,'',None),
 'I':('swp(); return s;',FH+S1+UH,'',None),
 'J':('take(); give(); return rdi(&s);',FH+S1*2+UH,'',None)},gc,'',k=gk)
fg='resource hs(k: int32) { let q: int32* where 0 == 0; owns li(q); fact q == &file::s; }\n'
gk2=fg+gk.replace('hi(0)','hs(0)'); FS='fold(li(&file::s)); fold(hs(0)); '; US='let { q: z } = unfold(hs(0)); unfold(li(z)); '
P('globnamed',A,CA,{
 'T':('take(); give(); return s;',FS+S1*2+US,'',None),
 'F':('take(); return s;',FS+S1,'',None),
 'G':('take(); return rdi(&s);',FS+S1,'',None),
 'H':('s = 5; touch(); return s;',S1+FS+S1+US+'have s == 5 by close(); ','',None),
 'I':('s = 5; take(); give(); return s;',S1+FS+S1*2+US+'have s == 5 by close(); ','',None)},gc,'',k=gk2)
P('globarr',A,CA,{
 'T':('messb(ga, 0, n); fillb(ga, 0, n); return ga[i];',S1*2,'',None),
 'F':('messb(ga, 0, n); return ga[i];',S1,'',None),
 'G':('messb(ga, 0, n); fillb(ga, 0, i); return ga[i];',S1*2,'',None),
 'H':('messb(ga, i, n); return rdb(ga, 0, n);',S1,'',None)},RQ+'consumes file::ga[0..n];','')
ga=RQ+'consumes file::ga[0..n]; '
P('globarrhid',A,CA,{
 'T':('take(); give(); return ga[i];',FC+S1*2+UC,'',ga+'requires 1 <= i; '),
 'F':('take(); give(); return ga[0];',FC+S1*2+UC,'',None),
 'G':('take(); return ga[0];',FC+S1,'',None),
 'H':('messb(ga, 1, n); take(); give(); fillb(ga, 1, n); return ga[0];',S1+FC+S1*3+UC,'',ga+'requires 1 <= i; ')},ga,'',k=xk)
E='step_until(function.exit); close(); '
def Q(n,body,cl,k=''):
    for v,(c,b) in body.items():
        open(f'{n}_{v}.c','w').write(PRE_C+f'int f({CA}) {{ {c} }}\n')
        open(f'{n}_{v}.click','w').write(f'verifying "{n}_{v}.c" as file;\n{PRE_K}{k}int32 f({A}) {{ {cl} }} by {{ {b} }}\n')
Q('globbr',{
 'T':('if (i) { mess(&s); s = 1; } return s;','branch { true => { '+E+'} false => { '+E+'} }'),
 'F':('if (i) { mess(&s); } return s;','branch { true => { '+S1*1+E+'} false => { '+E+'} }')},gc)
Q('globbrh',{
 'T':('if (i) { take(); give(); } return 0;',FH+'branch { true => { '+E+'} false => { '+E+'} }'),
 'F':('if (i) { take(); give(); } return s;',FH+'branch ensuring { owns hi(0); } { true => { '+S1*3+'} false => { '+S1+'} } '+UH+E),
 'G':('if (i) { take(); } return s;',FH+'branch ensuring { } { true => { '+S1*2+'} false => { '+S1+'} } '+E)},gc,k=gk)

pk=xk+'extern void lookp(uint8* q) { views lb(q); }\nextern void lookb(uint8* q) { owns lb(q); }\nresource pr(p: uint8*, n: int32) { owns p[0..n]; }\n'
FL='fold(lb(@)); '; UL='unfold(lb(@)); '
M='messb(buf, 0, n); '
P('foldpass',A,CA,{
 'T':('touch(); return 0;',FC+S1,'',None),
 'T2':('lookp(buf); return buf[0];',FL+S1+UL,'',None),
 'F':(M+'touch(); return 0;',S1+FC+S1,'',None),
 'G':(M+'look(); return 0;',S1+FC+S1,'',None),
 'H':(M+'lookp(buf); return 0;',S1+FL+S1,'',None),
 'I':(M+'lookb(buf); return buf[0];',S1+FL+S1+UL,'',None),
 'J':(M+'take(); return 0;',S1+FC+S1,'',None),
 'L':(M+'return 0;',S1+FC,'',W+' produces cb(0);'),
 'M':(M+'return 0;',S1+FL,'',W+' produces lb(buf);'),
 'N':(M+'return 0;',S1+'fold(pr(buf, n)); ','',W+' produces pr(buf, n);'),
 'O':(M+'return buf[0];',S1+FL+UL,'',None),
 'P':(M+'return 0;',S1+FC+'let { q: z } = unfold(cb(0)); fold(cb(0)); ','',W+' produces cb(0);'),
 'Q':(M+'lookp(buf); return 0;',S1+FC+'let { q: z } = unfold(cb(0)); fold(cb(0)); with (cb(0)) { } '+S1,'',None),
},W,'',k=pk)
def QB(n,m): Q(n,m,gc,k=gk)
Q('globbr',{
 'T':('if (i) { mess(&s); s = 1; } return s;','if i != 0 { '+E+'} else { '+E+'}'),
 'F':('if (i) { mess(&s); } return s;','if i != 0 { '+E+'} else { '+E+'}'),
 'G':('if (i) { mess(&s); s = 1; } else { mess(&s); } return s;','if i != 0 { '+E+'} else { '+E+'}')},gc)
Q('globbrh',{
 'T':('if (i) { take(); give(); } return 0;',FH+'if i != 0 { '+E+'} else { '+E+'}'),
 'H':('if (i) { take(); give(); } return s;',FH+'if i != 0 { '+E+'} else { '+E+'}'),
 'F':('if (i) { take(); give(); } return s;',FH+'branch ensuring { owns hi(0); } { true => { '+S1*3+'} false => { '+S1+'} } '+UH+E),
 'G':('if (i) { take(); } return s;',FH+'branch { true => { '+S1*2+'} false => { '+S1+'} } '+E)},gc,k=gk)
