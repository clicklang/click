exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
import re
D='''struct s { int a; int b; int *q; struct s *nx; }; struct w { struct s in; int z; };
int G; int GA[4]; struct s GS;
'''
E={
'take':('void take(int *o)','consumes o[0..1]; ensures *o == old(*o); '),'give':('void give(int *o)','produces o[0..1]; '),
'giveg':('void giveg(int *o)','produces o[0..1]; ensures *o > 0; '),
'taken':('void taken(int *o, int n)','requires n > 0; requires n < 5; consumes o[0..n]; ensures o[0] == old(o[0]); ensures n > 1 implies o[1] == old(o[1]); ensures n > 2 implies o[2] == old(o[2]); '),'given':('void given(int *o, int n)','requires n >= 0; produces o[0..n]; '),
'takes':('void takes(struct s *o)','consumes *o; ensures o->a == old(o->a); ensures o->b == old(o->b); '),'gives':('void gives(struct s *o)','produces *o; '),
'takea':('void takea(struct s *o)','consumes o->a; ensures o->a == old(o->a); '),'givea':('void givea(struct s *o)','produces o->a; '),
'takeb':('void takeb(struct s *o)','consumes o->b; ensures o->b == old(o->b); '),'giveb':('void giveb(struct s *o)','produces o->b; '),
'giveq':('void giveq(struct s *o)','views o->q; produces *o->q; '),
'givegl':('void givegl(void)','produces G; '),'takegl':('void takegl(void)','consumes G; ensures G == old(G); '),
'giveprt':('void giveprt(int *o)','owns o[0..1]; produces o[1..2]; '),
'givemid':('void givemid(int *o)','consumes o[0..1]; produces o[0..3]; '),
'vw':('void vw(int *o)','views o[0..1]; '),
'swp':('void swp(int *o, int *p)','consumes o[0..1]; produces p[0..1]; '),
'opt':('void opt(int *o, int c)','if c != 0 { produces o[0..1]; } '),
'pk':('void pk(int *o)','consumes o[0..1]; produces parked(o); '),'upk':('void upk(int *o)','consumes parked(o); produces o[0..1]; '),
'fr':('int *fr(void)','produces result[0..1]; ensures aligned(result, 4); '),
'mvq':('void mvq(struct s *o)','owns o->q; produces *o->q; '),
'other':('void other(int *o)','owns o[0..1]; '),
'get':('int *get(int *o)','produces o[0..1]; ensures result == o; '),
'gm':('int *gm(void)','produces result[0..1]; ensures result == &G; '),
}
def c(n,params,body,creq,stale,true=None,extra='',cparams=None):
    ds=[k for k in E if re.search(r'\b%s\('%k,body)]
    pre='abstract resource parked(p: int32*);\n' if 'pk' in ds or 'upk' in ds else ''
    def cs(p): return re.sub(r'\bint\b','int32',p).replace(' *','* ').replace('(void)','()')
    s=pre+extra
    for k in ds: s+='extern %s { %s}\n'%(cs(E[k][0]), E[k][1] if 'produces' in E[k][1] or 'consumes' in E[k][1] or 'owns' in E[k][1] or 'views' in E[k][1] else E[k][1]+'ensures 1 == 1; ')
    src=D+''.join(E[k][0]+';\n' for k in ds)+'int f(%s) { %s }\n'%(params or 'void',body)
    for k,v in (('F',stale),('T',true or '1 == 1')):
        cfd('l8b',k+'_'+n,src,s+'int32 f(%s) { %s ensures %s; }\n'%(cs(params),creq,v))
o='owns o[0..1]; requires *o == 5;'
c('id','int *o','take(o); give(o); return *o;',o,'result == 5')
c('two','int *o','take(o); give(o); take(o); give(o); return *o;',o,'result == 5')
c('wr','int *o','take(o); give(o); *o = 3; take(o); give(o); return *o;',o,'result == 3')
c('wrk','int *o','take(o); give(o); *o = 3; return *o;',o,'result == 5','result == 3')
c('var','int *o','int v = *o; take(o); give(o); return *o - v;',o,'result == 0')
c('n','int *o, int n','taken(o, n); given(o, n); return o[0];','requires n > 0; requires n < 5; owns o[0..n]; requires o[0] == 5;','result == 5')
c('n1','int *o, int n','taken(o, n); given(o, n); return o[1];','requires n == 2; owns o[0..n]; requires o[1] == 5;','result == 5')
c('nspl','int *o','take(o); given(o, 1); return o[0];',o,'result == 5')
c('joined','int *o','taken(o, 2); give(o); give(o + 1); return o[1];','owns o[0..2]; requires o[1] == 5;','result == 5')
c('st','struct s *o','takes(o); gives(o); return o->a;','owns *o; requires o->a == 5;','result == 5')
c('stb','struct s *o','takes(o); gives(o); return o->b;','owns *o; requires o->b == 5;','result == 5')
c('mem','struct s *o','takea(o); givea(o); return o->a;','owns *o; requires o->a == 5; requires o->b == 6;','result == 5')
c('memk','struct s *o','takea(o); givea(o); return o->b;','owns *o; requires o->a == 5; requires o->b == 6;','result == 5','result == 6')
c('memm','struct s *o','takeb(o); takea(o); giveb(o); givea(o); return o->a * 10 + o->b;','owns *o; requires o->a == 1; requires o->b == 6;','o->b == 6')
c('q','struct s *o','int *p = o->q; take(p); giveq(o); return *p;','owns o->q; owns *o->q; requires *o->q == 5;','result == 5')
c('q2','struct s *o','take(o->q); give(o->q); return *o->q;','owns o->q; owns *o->q; requires *o->q == 5;','result == 5')
c('q3','struct s *o','take(o->q); mvq(o); return *o->q;','owns o->q; owns *o->q; requires *o->q == 5;','result == 5')
c('q4','struct s *o','int *p = o->q; take(p); mvq(o); if (o->q == p) return *p; return 0;','owns o->q; owns *o->q; requires *o->q == 5;','result == 5 or result == 0')
c('loc','','int x = 5; take(&x); give(&x); return x;','','result == 5')
c('loc2','','int x = 5; int y = 6; take(&x); give(&x); return y;','','result == 5','result == 6')
c('locp','','int x = 5; int *p = &x; take(p); give(p); return x;','','result == 5')
c('locs','','struct s v; v.a = 5; v.b = 6; v.q = 0; v.nx = 0; takes(&v); gives(&v); return v.a;','','result == 5')
c('locsm','','struct s v; v.a = 5; v.b = 6; takea(&v); givea(&v); return v.a;','','result == 5')
c('locsk','','struct s v; v.a = 5; v.b = 6; takea(&v); givea(&v); return v.b;','','result == 5','result == 6')
c('arr','','int a[3]; a[0] = 4; a[1] = 5; a[2] = 6; take(&a[1]); give(&a[1]); return a[1];','','result == 5')
c('arrk','','int a[3]; a[0] = 4; a[1] = 5; a[2] = 6; take(&a[1]); give(&a[1]); return a[2];','','result == 5','result == 6')
c('arrg','','int a[3]; a[0] = 4; a[1] = 5; a[2] = 6; taken(a, 3); given(a, 3); return a[2];','','result == 6')
c('glob','','takegl(); givegl(); return G;','owns G; requires G == 5;','result == 5')
c('globp','','take(&G); givegl(); return G;','owns G; requires G == 5;','result == 5')
c('globp2','int *p','takegl(); give(p); return G;','owns G; requires G == 5; requires p == &G;','result == 5')
c('globr','','takegl(); int *p = gm(); return *p;','owns G; requires G == 5;','result == 5')
c('globr2','','takegl(); int *p = gm(); return G;','owns G; requires G == 5;','result == 5')
c('ali','int *o, int *p','take(o); give(p); return *o;',o+' requires o == p;','result == 5')
c('ali2','int *o, int *p','if (o == p) { take(o); give(p); return *o; } return 0;',o,'result == 5 or result == 0')
c('ret','int *o','take(o); int *p = get(o); return *p;',o,'result == 5')
c('ret2','int *o','take(o); int *p = get(o); return *o;',o,'result == 5')
c('prt','int *o','take(o + 1); giveprt(o); return o[1];','owns o[0..2]; requires o[1] == 5;','result == 5')
c('prt0','int *o','take(o + 1); giveprt(o); return o[0];','owns o[0..2]; requires o[0] == 5;','result == 5')
c('mid','int *o','taken(o + 1, 2); givemid(o); return o[2];','owns o[0..3]; requires o[2] == 5;','result == 5')
c('mid1','int *o','taken(o + 1, 2); givemid(o); return o[1];','owns o[0..3]; requires o[1] == 5;','result == 5')
c('pk','int *o','pk(o); upk(o); return *o;',o,'result == 5')
c('swp','int *o, int *p','take(p); swp(o, p); return *p;',o+' owns p[0..1]; requires *p == 6;','result == 6',None)
c('swpb','int *o, int *p','take(p); swp(o, p); give(o); return *o;',o+' owns p[0..1];','result == 5')
c('loop','int *o','for (int i = 0; i < 3; i++) { take(o); give(o); } return *o;',o,'result == 5')
c('loop1','int *o','int i = 0; while (i < 1) { take(o); give(o); i = i + 1; } return *o;',o,'result == 5')
c('br','int *o, int c','if (c) { take(o); give(o); } return *o;',o,'result == 5')
c('brk','int *o, int c','if (c) { take(o); give(o); return 5; } return *o;',o,'result == 6','result == 5')
c('gg','int *o','take(o); giveg(o); return *o;',o,'result == 5','result > 0')
c('two2','int *o, int *p','take(o); take(p); give(p); give(o); return *o;',o+' owns p[0..1];','result == 5')
c('keep2','int *o, int *p','take(p); give(p); return *o;',o+' owns p[0..1];','result == 4','result == 5')
c('keepv','int *o, int *p','take(p); give(p); return *o;','views o[0..1]; requires *o == 5; owns p[0..1];','result == 4','result == 5')
c('old','int *o','take(o); give(o); return *o;',o,'*o == old(*o)')
c('atpt','int *o','take(o); give(o); return *o;',o,'*o == at(statement(0).entry, *o)')
c('atpt2','int *o','take(o); give(o); return *o;',o,'result == at(statement(0).exit, *o)')
c('fresh','int *o','int *p = fr(); return *o;',o,'result == 4','result == 5')
c('calloc','int *o','int *p = fr(); *p = 3; int *q = fr(); return *p;','','result == 4','result == 3')
c('wrun','int *o','give(o); *o = 3; return 0;','','1 == 2')
c('wrret','int *o','give(o); *o = 3; return 0;','produces o[0..1];','*o == 4','*o == 3')
c('wrpart','int *o','given(o, 2); o[1] = 3; take(o + 1); return 0;','produces o[0..1];','1 == 2')
c('wrpart2','int *o','given(o, 2); o[1] = 3; take(o); return 0;','produces o[1..2];','1 == 2','o[1] == 3')
c('wralias','int *o, int *p','give(o); *o = 3; take(o); return 0;','owns p[0..1]; ','1 == 2')
