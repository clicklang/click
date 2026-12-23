exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
M='''#define __READ_ONCE(x) ({ typeof(x) __value; __value = x; __value; })
#define READ_ONCE(x) __READ_ONCE(x)
#define __WRITE_ONCE(x, value) ({ typeof(x) __value = (value); (*(volatile typeof(x) *)&(x)) = __value; __value; })
#define WRITE_ONCE(x, value) __WRITE_ONCE(x, value)
#define rcu_assign_pointer(p, v) ({ typeof(p) __value = (v); WRITE_ONCE(p, __value); })
#define likely(x) (x)
'''
D='''#define READ_ONCE(x) ({ typeof(x) __value; __value = x; __value; })
#define WRITE_ONCE(x, value) ({ typeof(x) __value = (value); (*(volatile typeof(x) *)&(x)) = __value; __value; })
'''
def g(n,k,body,pre='',res='result == 1',mac=M,sig='void',cs='',):
    for s,m in (('h',M),('d',D)):
        cfd('7715',k+'_'+n+s,m+pre+'int run(%s) { %s }\n'%(sig,body),cs+'int32 run() { ensures %s; }\n'%res)
g('plain','F','int __value = 5; return READ_ONCE(__value) == 5;'); g('wplain','F','int __value = 5; int x = 1; WRITE_ONCE(x, __value); return x == 5;')
g('dec','F','int __value = 5; int n = 1; int x = 1; WRITE_ONCE(x, n-->__value); return x == 0;'); g('dec2','F','int __value = 0; int n = 1; int x = 5; WRITE_ONCE(x, n-->__value); return x == 1;'); g('decr','F','int __value = 0; int n = 1; int a[2]; a[0] = 3; a[1] = 4; return READ_ONCE(a[n-->__value]) == 4;')
g('mac','F','int __value = 5; int x = 1; WRITE_ONCE(x, V); return x == 5;','#define V __value\n'); g('fmac','F','int __value = 5; int x = 1; WRITE_ONCE(x, V()); return x == 5;','#define V() __value\n'); g('paste','F','int __value = 5; int x = 1; WRITE_ONCE(x, V(ue)); return x == 5;','#define V(a) __val##a\n')
g('late','F','int __value = 5; int x = 1; WRITE_ONCE(x, V P); return x == 5;','#define P (0)\n#define V(a) __value\n'); g('late2','F','int __value = 5; int x = 1; W(x); return x == 5;','#define W(a) WRITE_ONCE(a, __value)\n'); g('late3','F','int __value = 5; int x = 1; WRITE_ONCE(x, V L 0)); return x == 5;','#define L (\n#define V(a) __value\n')
g('obj','F','int __value = 5; int x = 1; WO(x, __value); return x == 5;','#define WO WRITE_ONCE\n'); g('wrapr','F','int __value = 5; return R(__value) == 5;','#define R(y) READ_ONCE(y)\n'); g('nest','F','int __value = 5; int x = 1; WRITE_ONCE(x, READ_ONCE(__value)); return x == 5;'); g('lik','F','int __value = 5; int x = 1; WRITE_ONCE(x, likely(__value)); return x == 5;')
g('glob','F','int x = 1; WRITE_ONCE(x, __value); return x == 5;','enum { __value = 5 };\n'); g('szof','F','char __value = 5; int x = 7; WRITE_ONCE(x, sizeof(__value)); return x == 1;'); g('memb','T','struct s q; q.__value = 5; return READ_ONCE(q.__value) == 5;','struct s { int __value; };\n'); g('memsp','T','struct s q; q.__value = 5; return READ_ONCE(q . __value) == 5;','struct s { int __value; };\n'); g('base','F','struct s __value; __value.a = 5; return READ_ONCE(__value.a) == 5;','struct s { int a; };\n'); g('bspl','F','int __value = 5; int x = 1; WRITE_ONCE(x, __val\\\nue); return x == 5;'); g('cmt','F','int __value = 5; int x = 1; WRITE_ONCE(x, /*.*/__value); return x == 5;'); g('fl','F','int __value = 5; int x = 1; WRITE_ONCE(x, x < 1. ? 0 : __value); return x == 5;'); g('macdot','F','int __value = 5; int n = 3; int x = 1; WRITE_ONCE(x, n--D __value); return x == 0;','#define D >\n'); g('assn','F','int x = 1; int __value = 5; int y; y = WRITE_ONCE(x, __value); return y == 5;')
g('lval','F','int __value = 5; int y = 7; WRITE_ONCE(__value, y); return __value == 7;')
g('ctl','T','int __value = 5; int x = 1; WRITE_ONCE(x, 7); return READ_ONCE(x) == 7;'); g('ctl2','T','int v__value = 5; int x = 1; WRITE_ONCE(x, v__value); return x == 5;'); g('dectl','T','int k = 0; int n = 1; int x = 5; WRITE_ONCE(x, n-->k); return x == 1;')
