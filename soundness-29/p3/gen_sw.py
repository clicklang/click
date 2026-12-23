import os,itertools
R0='/tmp/claude-0/s/559362094638/scratchpad/p3/7640/'
os.makedirs(R0,exist_ok=True)
def c(n,body,k,pre='',cl='requires n == 1; ',params='int n',kp='int32 n',by=''):
    d=R0+n; os.makedirs(d,exist_ok=True)
    open(d+'/p.c','w').write(pre+'int f(%s) { %s }\n'%(params,body)); open(d+'/p.click','w').write('verifying "p.c";\nint32 f(%s) { %s ensures result == %d; } %s\n'%(kp,cl,k,by)); open(d+'/e','w').write(n)
# enclosing scope W wraps  { int x = 7; SW }
W={'for':'for (int i = 0; i < 1; i++) { %s }','while':'int i = 0; while (i < 1) { i++; %s }','do':'int i = 0; do { i++; %s } while (i < 1);','if':'if (n == 1) { %s }','else':'if (n != 1) { r = 3; } else { %s }','ifif':'if (n == 1) { if (n > 0) { %s } }','sw':'switch (n) { case 1: { %s break; } default: r = 0; }','swlast':'switch (n) { case 2: r = 1; break; case 1: { %s } }','forif':'for (int i = 0; i < 1; i++) { if (n == 1) { %s } }','ifthen':'if (n == 1) { %s } r = 0;','bare':'{ %s }'}
S={'brk':'switch (n) { case 1: p = &x; break; default: r = 0; }','brkm':'switch (n) { case 0: r = 1; break; case 1: p = &x; break; case 2: r = 2; }','fall':'switch (n) { case 1: p = &x; case 2: break; default: r = 0; }','cond':'switch (n) { case 1: p = &x; if (n == 1) break; r = 4; default: r = 0; }','inner':'switch (n) { case 1: switch (n) { case 1: p = &x; break; } break; default: r = 0; }','inner2':'switch (n) { case 1: { switch (n) { case 1: p = &x; break; default: r = 1; } } }','blk':'switch (n) { case 1: { p = &x; break; } default: r = 0; }','inloop':'switch (n) { case 1: for (;;) { p = &x; break; } break; default: r = 0; }','ifsw':'if (n == 1) { switch (n) { case 1: p = &x; break; default: r = 0; } }','def':'switch (n) { default: p = &x; break; case 5: r = 0; }','noend':'p = &x; switch (n) { case 5: r = 0; }','loc':'switch (n) { case 1: { int y = 7; p = &y; break; } default: r = 0; }','cont':'switch (n) { case 1: p = &x; break; case 2: r = 1; } '}
for (wn,w),(sn,s) in itertools.product(W.items(),S.items()):
    b='int r = 0; int *p = &r; '
    c('F_%s_%s'%(wn,sn),b+w%('int x = 7; '+s)+' return *p;',7)
    c('T_%s_%s'%(wn,sn),b+w%('int x = 7; '+(s.replace('p = &x;','p = &r; r = x;').replace('p = &y;','p = &r; r = y;')))+(' r = 7;' if wn=='ifthen' else '')+' return *p;',7)
for wn in ('for','while','do','forif'):
    c('F_%s_contsw'%wn,'int r = 0; int *p = &r; '+W[wn]%'int x = 7; switch (n) { case 1: p = &x; continue; default: r = 0; }'+' return *p;',7)
c('F_goto','int r = 0; int *p = &r; { int x = 7; switch (n) { case 1: p = &x; goto out; default: r = 0; } } out: return *p;',7)
# second iteration / write through dangling / address reuse
c('F_iter2','int r = 0; int *p = &r; for (int i = 0; i < 2; i++) { int x = 7; if (i == 1) { return *p; } switch (n) { case 1: p = &x; break; default: r = 0; } } return 7;',7); c('F_write','int r = 7; int *p = &r; for (int i = 0; i < 1; i++) { int x = 7; switch (n) { case 1: p = &x; break; default: r = 0; } } *p = 1; return r;',7)
c('F_cmp','int r = 0; int *p = &r; for (int i = 0; i < 1; i++) { int x = 7; switch (n) { case 1: p = &x; break; default: r = 0; } } return p != &r;',1)
c('F_struct','int r = 0; struct s q; q.p = &r; for (int i = 0; i < 1; i++) { int x = 7; switch (n) { case 1: q.p = &x; break; default: r = 0; } } return *q.p;',7,pre='struct s { int *p; };\n'); c('F_arr','int r = 0; int *p = &r; for (int i = 0; i < 1; i++) { int x[2]; x[0] = 7; x[1] = 7; switch (n) { case 1: p = x; break; default: r = 0; } } return *p;',7)
