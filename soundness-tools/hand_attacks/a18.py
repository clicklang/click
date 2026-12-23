# throwing / globals / callee-changed measures through function pointers and statics in loops
def Lp(inv,dec,end=''): return ' by { step_until(loop(0).entry); loop { '+inv+' decreases '+dec+'; } '+end+' step_until(function.exit); close(); }'
X='extern void bump() { owns g; ensures g == old(g) + 1; } extern int32 rd() { views g; ensures result == g; } '
I='invariant 0 <= i and i <= 3;'
def P(n,c,ens,pf,k='int32 f()',req='',sig='int f(void)',pre=''): T(n,'int g; void bump(void); int rd(void); '+pre+sig+' { '+c+' }',X+k+' { '+req+' ensures @; }'+pf,ens)
P('u1','int i = 0; g = 0; while (i < 3) { bump(); i = i + 1; } return g;',[('F','result == 0'),('F1','result == 1'),('T','result == 3')],Lp(I+' owns g; invariant g == i;','3 - i'),req='owns g;')
P('u2','int i = 0; g = 0; while (i < 3) { bump(); i = i + 1; } return g;',[('F','result == 0'),('F1','result == 1')],Lp(I+' views g; invariant g == 0;','3 - i'),req='owns g;')
P('u3','int i = 0; g = 0; while (i < 3) { bump(); i = i + 1; } return g;',[('F','result == 0'),('F1','result == 1')],Lp(I,'3 - i'),req='owns g;')
P('u4','int i = 0; g = 0; while (g < 3) { bump(); i = i + 1; } return i;',[('F','result == 0'),('T','result == 3')],Lp('owns g; invariant 0 <= g and g <= 3; invariant g == i;','3 - g'),req='owns g;')
P('u5','int i = 0; g = 0; while (i < 3) { i = i + 1; in(); } return g;',[('F','result == 0'),('T','result == 3')],Lp(I+' owns g; invariant g == i;','3 - i'),req='owns g;',pre='static void in(void) { g = g + 1; } ')
P('u6','int i = 0; g = 0; while (i < 3) { i = i + 1; in(); } return g;',[('F','result == 0')],Lp(I+' invariant g == 0;','3 - i'),req='owns g;',pre='static void in(void) { g = g + 1; } ')
P('u7','int i = 0; while (i < 3) { i = i + 1; c = in(); } return c;',[('F','result == 1'),('T','result == 3')],Lp(I+' owns g; invariant g == i; invariant i == 0 or c == i;','3 - i'),'int32 f(int32 c)','owns g; requires g == 0;','int f(int c)','static int in(void) { g = g + 1; return g; } ')
P('u8','int i = 0; int r = 0; while (i < 3) { r = cnt(); i = i + 1; } return r;',[('F','result == 1'),('F0','result == 0')],Lp(I,'3 - i'),pre='static int cnt(void) { static int k = 0; k = k + 1; return k; } ')
P('u9','int r = cnt(); r = cnt(); return r;',[('F','result == 1')],' by { step_until(function.exit); close(); }',pre='static int cnt(void) { static int k = 0; k = k + 1; return k; } ')
P('ua','int i = 0; while (i < 3) { static int k = 0; k = k + 1; g = k; i = i + 1; } return g;',[('F','result == 1'),('F0','result == 3')],Lp(I+' owns g; invariant i == 0 or g == 1;','3 - i'),req='owns g;')
P('ub','void (*p)(void) = in; int i = 0; while (i < 3) { p(); p = in2; i = i + 1; } return g;',[('F','result == 3')],Lp(I+' owns g; invariant g == i;','3 - i'),req='owns g; requires g == 0;',pre='static void in(void) { g = g + 1; } static void in2(void) { g = g + 5; } ')
