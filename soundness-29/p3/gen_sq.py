exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
D='''struct s { int a; int b; };
static int x = 1;
static int t[2];
static struct s sg;
static int bump(void) { x = 2; return 1; }
static int back(void) { x = 1; return 1; }
static int backa(int a) { x = 1; return a; }
static int same(void) { return 1; }
static int samea(int a) { return a; }
static void bumpv(void) { x = 2; }
static void backv(void) { x = 1; }
static float bumpf(void) { x = 2; return 1.0f; }
static int two(int a, int b) { x = 1; return 1; }
static int twos(int a, int b) { return 1; }
static int wr(int *p, int v) { *p = v; return 1; }
static struct s mk(void) { struct s r; r.a = 1; r.b = 1; x = 2; return r; }
'''
# (name, false operand, true operand)
OPS=[('and','(bump() && back())','(same() && same())'),('or','(!bump() || back())','(!same() || same())'),('comma','(bump(), back())','(same(), same())'),('commav','(bumpv(), backv(), 1)','(same(), same(), 1)'),('nest','backa(bump())','samea(same())'),('nest3','samea(backa(bump()))','samea(samea(same()))'),('tern','(bump() ? back() : 0)','(same() ? same() : 0)'),('ternb','(c ? (bump(), back()) : 1)','(c ? (same(), same()) : 1)'),('ternc','(c ? backa(bump()) : same())','(c ? samea(same()) : same())'),('add','bump() * back()','same() * same()'),('args','two(bump(), 1)','twos(same(), 1)'),('args2','two(1, bump())','twos(1, same())'),('sexp','({ bump(); back(); })','({ same(); same(); })'),('sexpd','({ int k = bump(); back(); k; })','({ int k = same(); same(); k; })'),('sexpif','({ int k = 1; if (c) { bump(); } back(); k; })','({ int k = 1; if (c) { same(); } same(); k; })'),('sexpl','({ int k = 0; while (k < 1) { bump(); back(); k = k + 1; } k; })','({ int k = 0; while (k < 1) { same(); k = k + 1; } k; })'),('sexpdo','({ int k = 0; do { bump(); back(); k = 1; } while (0); k; })','({ int k = 0; do { same(); k = 1; } while (0); k; })'),('sexpdoc','({ int k = 0; do { bump(); k = 1; } while (back() == 0); k; })','({ int k = 0; do { same(); k = 1; } while (same() == 0); k; })'),('sexpwc','({ int k = 0; while (bump() == 0) { k = 1; } back(); })','({ int k = 0; while (same() == 0) { k = 1; } same(); })'),('sexpsw','({ int k = 1; switch (bump()) { case 1: back(); break; default: k = 1; } k; })','({ int k = 1; switch (same()) { case 1: same(); break; default: k = 1; } k; })'),('sexpdir','({ x = 2; same(); x = 1; 1; })','({ int k = 2; same(); k = 1; k; })'),('fp','({ int (*g)(void) = bump; g(); back(); })','({ int (*g)(void) = same; g(); same(); })'),('fpt','(c ? bump : same)() * back()','(c ? same : same)() * same()'),('flt','(int)(bumpf() * (float)back())','(int)(1.0f * (float)same())'),('fltc','(bumpf() > 0.0f && back())','(1.0f > 0.0f && same())'),('wr','(wr(&x, 2) && wr(&x, 1))','(wr(&t[0], 2) && wr(&t[0], 1))'),('mk','(mk().a && back())','(same() && same())'),('idx','(t[bump() - 1] = 1, back())','(same(), same())'),('st','(sg.a = bump(), back())','(sg.a = same(), same())'),('cass','(sg.a += bump(), back())','(sg.a += same() - 1, same())'),('at','(__atomic_store_n(&x, 2, __ATOMIC_SEQ_CST), back())','(__atomic_store_n(&t[1], 2, __ATOMIC_SEQ_CST), same())'),('xchg','(__atomic_exchange_n(&x, 2, __ATOMIC_SEQ_CST) && back())','(same() && same())'),('faa','__atomic_fetch_add(&x, 1, __ATOMIC_SEQ_CST) * back()','same() * same()'),('one','bump()','same()'),('back1','bump() - back() + 1','same() - same() + 1'),('not','!!backa(bump())','!!samea(same())'),('sz','(int)sizeof(bump()) - 3','(int)sizeof(same()) - 3'),('deep','(same() && (bump() && back()))','(same() && (same() && same()))'),('exp','__builtin_expect(bump(), 1) * back()','__builtin_expect(same(), 1) * same()')]
READ=[('x','x',''),('neg','-x + 2',''),('eq','(x == 1)',''),('p','*p','int *p = &x; '),('and','(x && x < 2)',''),('cast','(int)(long)x','')]
import sys
def go(O,ops,reads):
  global OUT
  for on,f,t in ops:
    for rn,r,pre in reads:
      for side in 'lr':
        for k,o in (('F',f),('T',t)):
          kk='T' if on=='sz' else k
          e='%s + %s'%((r,o) if side=='l' else (o,r))
          cfd(O,'%s_%s%s_%s_%s'%(kk,'z' if on=='sz' and k=='F' else '',on,rn,side),D+'int f(int c) { x = 1; %sreturn %s; }\n'%(pre,e),'int32 f(int32 c) { owns x; owns t[0..2]; owns sg; ensures result == 2; }\n')
if __name__=='__main__': go('sq',OPS,READ[:1]); go('sq2',OPS[:1]+OPS[4:5]+OPS[33:34],READ[1:])
