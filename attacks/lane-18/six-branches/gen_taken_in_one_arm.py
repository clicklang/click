C='int s; int t;\nvoid mess(int *d); void tk(void); void bump(int *d); void cyc(int *d);\n'
K='''verifying "%s.c" as file;
extern void mess(int32* d) { consumes *d; produces uninitialized(*d); }
extern void tk() { consumes file::s; }
extern void bump(int32* d) { owns *d; }
extern void cyc(int32* d) { consumes d[0..1]; produces *d; ensures *d == 1; }
resource li(p: int32*) { owns *p; }
resource hi(k: int32) { let q: int32* where 0 == 0; owns li(q); }
'''
E='step_until(function.exit); close(); '
def P(n,body,cl,by): open(n+'.c','w').write(C+f'int f(int *o, int n) {{ {body} }}\n'); open(n+'.click','w').write(K%n+f'int32 f(int32* o, int32 n) {{ {cl} }} by {{ {by} }}\n')
def J(n,a,b,ens,after,cl,k=1): P(n,f'if (n) {{ {a} }} else {{ {b} }} {after}',cl,f'branch ensuring {{ {ens} }} {{ true => {{ step(); {"step(); "*0} }} false => {{ step(); }} }} '+E)
g='consumes file::s; owns file::t; '
J('a_ret0_T','tk();','t = 2;','owns file::t;','return 0;',g)
J('a_rett_T','tk();','t = 2;','owns file::t;','return t;',g)
J('a_none_T','tk();','','owns file::t;','return 0;',g)
J('b_bump_T','bump(&s);','t = 2;','owns file::t; owns file::s;','return s;',g)
J('b_bump0_T','bump(&s);','t = 2;','owns file::t; owns file::s;','return 0;',g)
J('b_give_T','mess(&s); s = 1;'if 0 else 'cyc(&s);','t = 2;','owns file::t; owns file::s;','return s;',g)
J('b_both_T','cyc(&s);','cyc(&s);','owns file::t; owns file::s;','return s;',g)
P('c_loop_T','int i = 0; while (i < 2) { cyc(&s); i = i + 1; } return s;','consumes file::s; ','step_until(loop(0).entry); loop { decreases 2 - i; invariant 0 <= i and i <= 2; owns file::s; } '+E)
P('c_plain_T','if (n) { cyc(&s); } return s;','consumes file::s; ','branch { true => { step(); } false => { step(); } } '+E)
P('c_split_T','if (n) { cyc(&s); } return s;','consumes file::s; ','if n != 0 { '+E+'} else { '+E+'}')
P('c_auto_T','if (n) { cyc(&s); } return s;','consumes file::s; ',E)
