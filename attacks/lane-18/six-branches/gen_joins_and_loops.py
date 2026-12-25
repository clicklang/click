C='int s; int t;\nvoid mess(int *d); void tk(void); void bump(int *d);\n'
K='''verifying "%s.c" as file;
extern void mess(int32* d) { consumes *d; produces uninitialized(*d); }
extern void tk() { consumes file::s; }
extern void bump(int32* d) { owns *d; }
resource li(p: int32*) { owns *p; }
resource hi(k: int32) { let q: int32* where 0 == 0; owns li(q); }
'''
E='step_until(function.exit); close(); '
def P(n,body,cl,by): open(n+'.c','w').write(C+f'int f(int *o, int n) {{ {body} }}\n'); open(n+'.click','w').write(K%n+f'int32 f(int32* o, int32 n) {{ {cl} }} by {{ {by} }}\n')
L='int i = 0; int r = 0; while (i < 2) { %s i = i + 1; } %s'
def W(n,b,after,inv,cl):
    P(n,L%(b,after),cl,f'step_until(loop(0).entry); loop {{ decreases 2 - i; invariant 0 <= i and i <= 2; {inv} }} '+E)
o='owns *o; '
W('lp_T','bump(o);','return s;','invariant owns *o;' if 0 else 'owns *o; ',o)
W('lp_F','r = s; if (i == 0) { tk(); }','return 0;','',o+'consumes file::s; ')
W('lp_G','if (i == 0) { tk(); }','return s;','',o+'consumes file::s; ')
W('lp_T2','r = s;','return s;','',o)
W('lp_H','bump(o);','tk(); return s;','owns *o; ',o+'consumes file::s; ')
W('lp_I','bump(o);','return s;','owns *o; ',o+'consumes file::s; ')
B='branch ensuring { @ } { true => { %s } false => { %s } } '
def J(n,a,b,t,f,after,cl,fin=''): P(n,f'if (n) {{ {a} }} else {{ {b} }} {after}',cl,(B.replace('@','owns file::t;' if 'owns file::t' in cl else '')%('step(); '+t,'step(); '+f))+fin+E)
g='consumes file::s; '
J('jn_T','t = 1;','t = 2;','','','return s;','owns file::t; ')
J('jn_F','tk();','t = 2;','','','return s;','owns file::t; '+g)
J('jn_G','t = 2;','tk();','','','return s;','owns file::t; '+g)
J('jn_H','tk();','tk();','','','return s;',g)
J('jn_I','tk();','tk();','','','return t;',g)

W('lp_J','if (i == 1) { r = s; } if (i == 0) { tk(); }','return 0;','if i == 0 { owns file::s; }',o+'consumes file::s; ')
W('lp_K','if (i == 0) { tk(); }','return s;','if i == 0 { owns file::s; }',o+'consumes file::s; ')
W('lp_L','if (i == 0) { mess(&s); }','return s;','if i == 0 { owns file::s; }',o+'consumes file::s; ')
W('lp_T3','if (i == 0) { tk(); }','return t;','if i == 0 { owns file::s; }',o+'consumes file::s; ')

P('jn_M','int r; r = 0; if (n) { tk(); t = 1; } else { t = 2; } return s;','owns file::t; consumes file::s; ','if n != 0 { '+E+'} else { '+E+'}')
P('jn_N','if (n) { tk(); } if (n) { return 0; } return s;','consumes file::s; ','if n != 0 { '+E+'} else { '+E+'}')
