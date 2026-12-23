exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
def a(n,c,ck):
    for k,v in ck.items(): cfd('7723b',k+'_'+n,c,v)
def hv(n,body,pre,true,false,sig='void',cs='',con='',post='1 == 1'):
    # try the have after each step count
    for j in range(1,6):
        for k,v in (('T',true),('F',false)):
            cfd('7723b','%s_%s%d'%(k,n,j),pre+'int f(%s) { %s }\n'%(sig,body),'int32 f(%s) { %s ensures %s; } by { %shave %s by { close(); } step_until(function.exit); close(); }\n'%(cs,con,post,'step(); '*j,v))
hv('g','g = 1; { int g = 7; } k = 3; k = 4; return g;','int g;\nint k;\n','g == 1','g == 7',con='owns g; owns k;')
hv('gb','g = 1; while (1) { int g = 7; break; } k = 3; return g;','int g;\nint k;\n','g == 1','g == 7',con='owns g; owns k;')
hv('y','int y = 3; { int y = 5; } int k = 3; k = 4; return y;','','y == 3','y == 5')
hv('p','{ int y = 5; } int k = 3; k = 4; return y;','','y == 3','y == 5',sig='int y',cs='int32 y',con='requires y == 3;')
hv('sib','int k = 0; { int y = 5; } { int z = 2; k = z; } k = 4; return k;','','k >= 0','y == 5 and y == 6')
hv('sib2','int y = 3; { int y = 5; } { int y; k = 4; } return y;','int k;\n','y == 3','y == 5',con='owns k;')
hv('sib3','{ int y = 5; } { int y; k = 4; k = 5; } return 0;','int k;\n','k >= 0 or k < 0','y == 5',con='owns k;')
hv('late','{ int y = 5; } int y; k = 4; y = 3; return y;','int k;\n','k >= 0 or k < 0','y == 5',con='owns k;')
hv('lateg','g = 1; { int g = 5; } int g; k = 4; g = 3; return g;','int k;\nint g;\n','k >= 0 or k < 0','g == 5',con='owns k; owns g;')
hv('sw','g = 1; switch (1) { case 1: { int g = 7; break; } } k = 3; return g;','int g;\nint k;\n','g == 1','g == 7',con='owns g; owns k;')
hv('se','g = 1; k = ({ int g = 7; g; }); k = 3; return g;','int g;\nint k;\n','g == 1','g == 7',con='owns g; owns k;')
for s in range(1,7):
  for w in ('entry','exit'):
    for n,e,t,x in (('aty','int y = 3; { int y = 5; } int k = 3; return y;','3','5'),('atb','int y = 3; while (1) { int y = 5; break; } int k = 3; return y;','3','5'),('atl','int y = 3; { int z = 0; } int k = 3; { int y = 5; } return y;','3','5')):
      for k,v in (('T',t),('F',x)):
        cfd('7723b','%s_%s%d%s'%(k,n,s,w),'int f(void) { %s }\n'%e,'int32 f() { ensures at(statement(%d).%s, y) == %s; }\n'%(s,w,v))
# loops
L='int g;\nint f(int n) { g = 1; int i = 0; while (i < n) { { int g = 7; } i = i + 1; } return g; }\n'
LB='int g;\nint f(int n) { g = 1; int i = 0; while (i < n) { int g = 7; i = i + 1; } return g; }\n'
LC='int g;\nint f(int n) { g = 1; int i = 0; while (i < n) { { int g = 7; g = 8; } g = g; i = i + 1; } return g; }\n'
for n,c in (('l',L),('lb',LB),('lc',LC)):
  for k,v in (('T',1),('F',7),('F',8)):
    cfd('7723b','%s_%s%d'%(k,n,v),c,'int32 f(int32 n) { owns g; requires 1 <= n; requires n <= 9; ensures result == %d; } by { step_until(loop(0).entry); loop { owns g; decreases n - i; invariant i <= n; invariant i == 0 or g == %d; maintain by { step_until(loop(0).exit); close(); } } step_until(function.exit); close(); }\n'%(v,v))
    cfd('7723b','%s_%sw%d'%(k,n,v),c,'int32 f(int32 n) { owns g; requires 1 <= n; requires n <= 9; ensures result == %d; } by { step_until(loop(0).entry); loop { owns g; decreases n - i; invariant i <= n; invariant g == 1 or g == %d; maintain by { step_until(loop(0).exit); close(); } } step_until(function.exit); close(); }\n'%(v,v))
