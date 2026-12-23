H="#include <stdint.h>\n#include <stdlib.h>\n"
M="int *q = malloc(16); if (q == 0) return 0; int r = 0; "
G="int g(int *old) { %s if (old == q) r = 7; free(q); return r; }\n"%M
g0="int32 g(int32* old) { ensures result == 0; } "
R="ensures result == 0;"
# name: (kind, group, C, click, runner function or None, extra gcc flags)
C={}
def F(n,grp,c,k,run,fl=""): C[n]=("F",grp,H+c,k,run,fl)
def T(n,grp,c,k): C[n]=("T",grp,H+c,k,None,"")
W="if ((uintptr_t)%s == (uintptr_t)%s) return 7; return 0; }"
# 8: words
F("w_reuse","8","int f(void) { int *p = malloc(16); if (p == 0) return 0; uintptr_t x = (uintptr_t)p; free(p); int *q = malloc(16); if (q == 0) return 0; uintptr_t y = (uintptr_t)q; free(q); if (x == y) return 7; return 0; }",f"int32 f() {{ {R} }}","f")
F("w_tag","8","int f(void) { int *p = malloc(16); if (p == 0) return 0; uintptr_t x = (uintptr_t)p | 1; free(p); int *q = malloc(16); if (q == 0) return 0; uintptr_t y = (uintptr_t)q | 1; free(q); if (x == y) return 7; return 0; }",f"int32 f() {{ {R} }}","f")
F("w_scope","8","int f(int c) { uintptr_t x = 0; uintptr_t y = 1; if (c) { int a[4]; a[0] = 1; x = (uintptr_t)a; } if (c) { int b[4]; b[0] = 1; y = (uintptr_t)b; } if (x == y) return 7; return 0; }\nint r(void) { return f(1); }",f"int32 f(int32 c) {{ {R} }}","r")
F("w_end","8","int ga[2]; int gb[2]; int f(void) { if ((uintptr_t)(ga + 2) == (uintptr_t)gb) return 7; if ((uintptr_t)(gb + 2) == (uintptr_t)ga) return 7; return 0; }",f"int32 f() {{ {R} }}","f","-fno-common -fno-toplevel-reorder")
F("w_loaded","8","struct s { int *p; }; int f(struct s *s) { uintptr_t old = (uintptr_t)s->p; int *q = malloc(16); if (q == 0) return 0; int r = 0; if (old == (uintptr_t)q) r = 7; free(q); return r; }\nint r(void) { struct s s; int *p = malloc(16); if (p == 0) return 0; s.p = p; free(p); return f(&s); }","int32 f(struct s* s) { views s->p; ensures result == 0; }","r")
# 86: stale heap pointers against a fresh block
F("p_arg","86",G+"int f(void) { int *p = malloc(16); if (p == 0) return 0; free(p); return g(p); }",g0+f"int32 f() {{ {R} }}","f")
F("p_cell","86","int g(int **pp) { int *old = *pp; "+M+"if (old == q) r = 7; free(q); return r; }\nint f(void) { int *p = malloc(16); if (p == 0) return 0; int *c[1]; c[0] = p; free(p); return g(c); }",f"int32 g(int32** pp) {{ views pp[0]; {R} }} int32 f() {{ {R} }}","f")
F("p_field","86","struct s { int *p; int n; }; int g(struct s *s) { "+M+"if (s->p == q) r = 7; free(q); return r; }\nint f(void) { struct s s; s.n = 0; int *p = malloc(16); if (p == 0) return 0; s.p = p; free(p); return g(&s); }",f"int32 g(struct s* s) {{ views s->p; {R} }} int32 f() {{ {R} }}","f")
F("p_byval","86","struct s { int *p; int n; }; int g(struct s s) { "+M+"if (s.p == q) r = 7; free(q); return r; }\nint f(void) { struct s s; s.n = 0; int *p = malloc(16); if (p == 0) return 0; s.p = p; free(p); return g(s); }",f"int32 g(struct s s) {{ {R} }} int32 f() {{ {R} }}","f")
F("p_stored_after","86","int g(int **pp) { int *old = *pp; "+M+"if (old == q) r = 7; free(q); return r; }\nint f(void) { int *c[1]; int *p = malloc(16); if (p == 0) return 0; free(p); c[0] = p; return g(c); }",f"int32 g(int32** pp) {{ views pp[0]; {R} }} int32 f() {{ {R} }}","f")
F("p_ret","86",G+"int *mk(void) { int *p = malloc(16); if (p != 0) free(p); return p; }\nint f(void) { int *p = mk(); return g(p); }",g0+"int32* mk() { ensures true; } int32 f() { ensures result == 0; }","f")
# 34: parameter one past the end / against a local
F("l_param","34","int f(int *p) { int c[2]; c[0] = 1; return p == c; }",f"int32 f(int32* p) {{ {R} }}",None)
F("h_param","34","int f(int *old) { "+M+"if (old == q) r = 7; free(q); return r; }",f"int32 f(int32* old) {{ {R} }}",None)
F("l_field","34","struct s { int *p; }; int f(struct s *s) { int c[2]; c[0] = 1; return s->p == c; }",f"int32 f(struct s* s) {{ views s->p; {R} }}",None)
# 74: locals whose lifetime ended
F("d_scope","74","int f(int c) { int *p = 0; int *q = 0; if (c) { int a[4]; a[0] = 1; p = a; } if (c) { int b[4]; b[0] = 1; q = b; if (p == q) return 7; } return 0; }\nint r(void) { return f(1); }",f"int32 f(int32 c) {{ {R} }}","r")
F("d_callee","74","void mk(int **o) { int x[4]; x[0] = 1; *o = x; }\nint g(int *a) { int x[4]; x[0] = 0; if (a == x) return 7; return 0; }\nint f(void) { int *c[1]; c[0] = 0; mk(c); return g(c[0]); }",f"void mk(int32** o) {{ owns o[0]; }} int32 g(int32* a) {{ {R} }} int32 f() {{ {R} }}","f")
F("d_block","74/57","int f(void) { int *p = 0; int r = 0; { int a[4]; a[0] = 1; p = a; } { int b[4]; b[0] = 1; if (p == b) r = 7; } return r; }",f"int32 f() {{ {R} }}","f")
F("d_loop","74","int f(void) { int *p = 0; int r = 0; for (int i = 0; i < 2; i++) { int a[4]; a[0] = i; if (i == 0) p = a; else if (p == a) r = 7; } return r; }",f"int32 f() {{ {R} }}","f")
F("d_two","74","void mk(int **o) { int x[4]; x[0] = 1; *o = x; }\nint g(int **o) { int x[4]; x[0] = 1; if (*o == x) return 7; return 0; }\nint f(void) { int *c[1]; c[0] = 0; mk(c); return g(c); }",f"void mk(int32** o) {{ owns o[0]; }} int32 g(int32** o) {{ views o[0]; {R} }} int32 f() {{ {R} }}","f","-fno-inline")
F("e_param","34","int g(int *p) { int b[1]; return (unsigned long)p == (unsigned long)b; }\nint f(void) { int a[1]; return g(a + 1); }",f"int32 g(int32* p) {{ {R} }} int32 f() {{ {R} }}","f")
F("w_adj","8/34","int f(void) { int a[1]; int b[1]; return (unsigned long)(a + 1) == (unsigned long)b; }",f"int32 f() {{ {R} }}","f")
F("d_ret2","74","int *m1(void) { int x[4]; int *p = x; x[0] = 1; return p; }\nint *m2(void) { int x[4]; int *p = x; x[0] = 2; return p; }\nint f(void) { int *a = m1(); int *b = m2(); if (a == b) return 7; return 0; }",f"int32* m1() {{ ensures true; }} int32* m2() {{ ensures true; }} int32 f() {{ {R} }}","f")
# true claims
T("t_live2","live storage","int f(void) { int a[2]; int b[2]; a[0] = 0; b[0] = 0; if (a == b) return 7; return 0; }",f"int32 f() {{ {R} }}")
T("t_heap2","live storage","int f(void) { int *p = malloc(8); if (p == 0) return 0; int *q = malloc(8); if (q == 0) { free(p); return 0; } int r = 0; if (p == q) r = 7; free(p); free(q); return r; }",f"int32 f() {{ {R} }}")
T("t_glob","live storage","int ga[2]; int gb[2]; int f(void) { if (ga == gb) return 7; return 0; }",f"int32 f() {{ {R} }}")
T("t_words","live words","int f(void) { int a[2]; int b[2]; a[0] = 0; b[0] = 0; if ((uintptr_t)a == (uintptr_t)b) return 7; return 0; }",f"int32 f() {{ {R} }}")
T("t_wordheap","live words","int f(void) { int *p = malloc(8); if (p == 0) return 0; int *q = malloc(8); if (q == 0) { free(p); return 0; } int r = 0; if ((uintptr_t)p == (uintptr_t)q) r = 7; free(p); free(q); return r; }",f"int32 f() {{ {R} }}")
for n,res in(("owned","owns old[0];"),("viewed","views old[0];")):
  T("t_param_"+n,"live parameter",G,f"int32 g(int32* old) {{ {res} {R} }}")
  T("t_local_"+n,"live parameter","int f(int *p) { int c[2]; c[0] = 1; return p == c; }",f"int32 f(int32* p) {{ {res.replace('old','p')} {R} }}")
  T("t_field_"+n,"live parameter","struct n { struct n *next; int v; }; int f(struct n *a) { struct n *q = malloc(sizeof(struct n)); if (q == 0) return 0; int r = 0; if (a->next == q) r = 7; free(q); return r; }",f"int32 f(struct n* a) {{ {res.split()[0]} *a; {res.split()[0]} *(a->next); {R} }}")
T("t_param_null","undecidable from contract",G+"int f(void) { return g(0); }",g0+f"int32 f() {{ {R} }}")
T("t_param_live_nocontract","undecidable from contract",G+"int f(void) { int a[4]; a[0] = 0; return g(a); }",g0+f"int32 f() {{ {R} }}")
T("t_freed_null","moving a freed pointer","struct s { int *p; }; int f(struct s *s) { int *p = s->p; free(p); s->p = 0; return 0; }",f"int32 f(struct s* s) {{ owns s->p; consumes allocation(s->p, 4); consumes s->p[0]; {R} }}")
T("t_freed_pass","moving a freed pointer","int k(int *p) { return 0; }\nint f(void) { int *p = malloc(16); if (p == 0) return 0; free(p); return k(p); }",f"int32 k(int32* p) {{ {R} }} int32 f() {{ {R} }}")
T("t_freed_return","moving a freed pointer","int *f(void) { int *p = malloc(16); if (p == 0) return 0; free(p); return p; }","int32* f() { ensures true; }")
T("t_freed_store","moving a freed pointer","int f(void) { int *c[1]; int *p = malloc(16); if (p == 0) return 0; free(p); c[0] = p; return 0; }",f"int32 f() {{ {R} }}")
X="#include <stdlib.h>\nint *fresh_int(void);\n"
for n,res in(("bare",""),("viewed","views held[0..1];")):
  T("t_allocates_"+n,"live parameter" if res else "undecidable from contract",X+"int differs(int *held) { int *p = fresh_int(); int d = p != held; free(p); return d; }",f"extern int32* fresh_int() {{ allocates(result, 4); produces *result; ensures result != 0; }} int32 differs(int32* held) {{ {res} ensures result == 1; }}")
F("n_end","34","int f(int *p) { int c[2]; c[0] = 1; return p == c + 2; }",f"int32 f(int32* p) {{ views p[0]; {R} }}",None)
F("n_end_word","34","int f(int *p) { int c[2]; c[0] = 1; return (unsigned long)p == (unsigned long)(c + 2); }",f"int32 f(int32* p) {{ views p[0]; {R} }}",None)
F("n_loop_scalar","74","int f(void) { int *p = 0; int r = 0; for (int i = 0; i < 2; i++) { int x; if (p == &x) r = 7; x = i; p = &x; } return r; }",f"int32 f() {{ {R} }}","f")
