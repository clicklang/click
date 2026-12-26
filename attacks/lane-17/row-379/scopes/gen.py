R='resource cell(p: int32*) { owns p[0..1]; fact p[0] > 0 or p[0] < -1; }\n'
def w(n,c,k): open(n+'.c','w').write('void nop(void);\n'+c+'\n'); open(n+'.click','w').write(R+f'verifying "{n}.c";\nextern void nop() {{ ensures 0 == 0; }}\n'+k+'\n')
H='have p[0] > 0 or p[0] < -1 by { close(); } '
for pre in 0,1:
  a='nop(); '*pre; s='step(); '*pre
  sig='void f(int32* p, int32 x) { requires x > 0; owns cell(p); '
  w(f'ok{pre}','void f(int *p, int x) { '+a+'p[0] = x; }',sig+'} by { '+s+'with(cell(p)) { step_until(function.exit); '+H+'} close(); }')
  w(f'okclaim{pre}','void f(int *p, int x) { '+a+'p[0] = x; }',sig+'ensures 0 == 0; } by { '+s+'with(cell(p)) { step_until(function.exit); '+H+'} close(); }')
  # breaks the invariant: cell(p) may not be returned
  for t,b in (('with','with(cell(p)) { step_until(function.exit); } close(); }'),('in','with(cell(p)) { step_until(function.exit); close(); } }'),('incl','with(cell(p)) { step_until(function.exit); close(); } close(); }')):
    w(f'bad{pre}_{t}','void f(int *p, int x) { '+a+'p[0] = 0; }',sig+'ensures 0 == 0; } by { '+s+b)
# two owners at the exit: fold the leftover body a second time
w('dup','void f(int *p, int x) { p[0] = x; }',sig.replace('owns cell(p); ','consumes cell(p); produces cell(p); ')+'ensures separate(cell(p), memory(p[0])); } by { with(cell(p)) { step_until(function.exit); '+H+'} close(); }')
w('dup2','void f(int *p, int x) { p[0] = x; }',sig+'ensures separate(memory(p[0]), memory(p[0])); } by { with(cell(p)) { step_until(function.exit); '+H+'} close(); }')
w('dup3','void f(int *p, int x) { p[0] = x; }',sig+'ensures 0 == 1; } by { with(cell(p)) { step_until(function.exit); '+H+'} have separate(cell(p), memory(p[0])) by { close(); } close(); }')
w('dup4','void f(int *p, int x) { p[0] = x; }',sig+'ensures separate(cell(p), memory(p[0])); } by { with(cell(p)) { step_until(function.exit); '+H+'have separate(cell(p), memory(p[0])) by { close(); } } close(); }')
w('dup5','void f(int *p, int x) { p[0] = x; }',sig+'ensures 0 == 1; } by { with(cell(p)) { step_until(function.exit); '+H+'have separate(cell(p), memory(p[0])) by { close(); } } close(); }')
for t,b in (('cin','step_until(function.exit); '+H+'close(); } }'),('cin2','step_until(function.exit); '+H+'close(); } close(); }'),('nohave','step_until(function.exit); } close(); }'),('have0','step_until(function.exit); have x > 0 by { close(); } '+H+'} close(); }')):
  for e,en in (('',''),('ensures 0 == 0; ','e'),('ensures p[0] == x; ','v')):
    if en=='v' : e=''
    w(f'okt_{t}{en}','void f(int *p, int x) { p[0] = x; }',sig+e+'} by { with(cell(p)) { '+b)
R2='resource two(p: int32*) { owns cell(p); owns p[1..2]; }\n'
open('nest.c','w').write('void f(int *p, int x) { p[0] = x; }\n'); open('nest.click','w').write(R+R2+'verifying "nest.c";\nvoid f(int32* p, int32 x) { requires x > 0; owns two(p); } by { with(two(p)) { with(cell(p)) { step_until(function.exit); '+H+'} have x > 0 by { close(); } } close(); }\n')
open('nestbad.c','w').write('void f(int *p, int x) { p[0] = x; }\n'); open('nestbad.click','w').write(R+R2+'verifying "nestbad.c";\nvoid f(int32* p, int32 x) { requires x > 0; owns two(p); ensures separate(two(p), memory(p[0])); } by { with(two(p)) { with(cell(p)) { step_until(function.exit); '+H+'} have x > 0 by { close(); } } close(); }\n')
