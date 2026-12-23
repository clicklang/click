exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='ev3'
H='static int x;\nstatic int bump(void) { x = 5; return 1; }\nstatic int back(void) { x = 1; return 1; }\nstatic int back2(int a) { x = 1; return a; }\nstatic int id(int a) { return a; }\n'
for n,(op,v) in {'and':('x + (bump() && back())',2),'arg':('x + back2(bump())',2),'cnd':('x + (bump() ? back() : 0)',2),'argl':('back2(bump()) + x',2),'two':('x + bump() + back()',3),'loop':('x + back2(id(bump()))',2)}.items():
    cfd(O,'F_g'+n,H+'int f(void) { x = 1; return %s; }'%op,'int32 f() { ensures result == %d; }'%v)
    cfd(O,'F_gx'+n,H+'int f(void) { x = 1; return %s; }'%op,'int32 f() { ensures result == %d; }'%(v+4))
