R='''resource bb(b: struct box*) { let q: int32* where b->p == q; owns b->p; owns q[0..1]; owns allocation(q, 4); }
resource outer(b: struct box*) { owns bb(b); }
resource outer2(b: struct box*) { owns outer(b); }
abstract resource hid(b: struct box*);
extern void renew(struct box* b) { owns bb(b); }
extern void renew_open(struct box* b) { owns b->p; owns b->p[0..1]; owns allocation(b->p, 4); }
extern void renew_outer(struct box* b) { owns outer2(b); }
extern void leak(struct box* b) { owns b->p; }
extern void wrap(struct box* b) { consumes bb(b); produces outer2(b); }
extern void hide(struct box* b) { consumes bb(b); produces hid(b); }
extern void show(struct box* b) { consumes hid(b); produces bb(b); }
extern void move(struct box* b, struct box* c) { consumes bb(b); consumes c->p; produces bb(c); produces b->p; }
extern int32* peek(struct box* b) { views bb(b); }
extern int32* peekeq(struct box* b) { views bb(b); ensures result == b->p; }
extern void fill(struct box* b) { consumes b->p; produces bb(b); }
extern void other(int32* x) { owns *x; }
'''
H='''struct box { int *p; int v; };
void renew(struct box *b); void renew_open(struct box *b); void renew_outer(struct box *b); void leak(struct box *b);
void wrap(struct box *b); void hide(struct box *b); void show(struct box *b); void move(struct box *b, struct box *c);
int *peek(struct box *b); int *peekeq(struct box *b); void fill(struct box *b); void other(int *x);
'''
E='step_until(function.exit); close();'
W='with (bb(b)) { step(); }'
OP='owns b->p; owns b->p[0..1]; owns allocation(b->p, 4);'
# name: (C body, owns, proof)
P={
'plain':('renew(b); return b->p == q;','owns bb(b);',''),
'with':('renew(b); int d = b->p == q; return d;','owns bb(b);','step(); step(); '+W+E),
'unf':('renew(b); int d = b->p == q; return d;','owns bb(b);','step(); unfold(bb(b)); step(); step(); fold(bb(b)); '+E),
'obs':('renew(b); int d = b->p == q; return d;','owns bb(b);','step(); observe(bb(b)); '+E),
'read_with':('renew(b); int *r = b->p; int d = r == q; return d;','owns bb(b);','step(); step(); '+W+E),
'if':('if (k) { renew(b); } return b->p == q;','owns bb(b);',''),
'ifelse':('if (k) { renew(b); } else { v = 1; } int d = b->p == q; return d;','owns bb(b);',''),
'ifother':('if (k) { v = 1; } else { renew(b); v = 2; } int *r = b->p; return r == q;','owns bb(b);',''),
'arms':('if (k) { renew(b); return b->p == q; } return 0;','owns bb(b);',''),
'loop':('int i = 0; while (i < 3) { renew(b); i = i + 1; } return b->p == q;','owns bb(b);','step_until(loop(0).entry); loop { invariant 0 <= i and i <= 3; decreases 3 - i; } '+E),
'loopown':('int i = 0; while (i < 3) { renew(b); i = i + 1; } return b->p == q;','owns bb(b);','step_until(loop(0).entry); loop { owns bb(b); invariant 0 <= i and i <= 3; decreases 3 - i; } '+E),
'loopbrk':('while (k) { renew(b); break; } return b->p == q;','owns bb(b);','loop { decreases 1; } '+E),
'loopin':('int i = 0; int d = 0; while (i < 3) { d = b->p == q; renew(b); i = i + 1; } return d;','owns bb(b);','step_until(loop(0).entry); loop { invariant 0 <= i and i <= 3; invariant d == 0 or d == 1; decreases 3 - i; } '+E),
'loopaft':('renew(b); int i = 0; int d = 0; while (i < 3) { d = b->p == q; i = i + 1; } return d;','owns bb(b);','step_until(loop(0).entry); loop { invariant 0 <= i and i <= 3; invariant d == 0 or d == 1; decreases 3 - i; } '+E),
'looptest':('renew(b); while (b->p == q) { v = 1; break; } return 0;','owns bb(b);','step_until(loop(0).entry); loop { decreases 1; } '+E),
'open':('renew_open(b); return b->p == q;',OP,''),
'openfold':('renew_open(b); int d = b->p == q; return d;','owns bb(b);','unfold(bb(b)); step(); fold(bb(b)); step(); unfold(bb(b)); step(); step(); fold(bb(b)); '+E),
'openfold2':('renew_open(b); int d = b->p == q; return d;','owns bb(b);','with (bb(b)) { step(); } '+E),
'openloop':('int i = 0; while (i < 3) { renew_open(b); i = i + 1; } int d = b->p == q; return d;','owns bb(b);','step_until(loop(0).entry); unfold(bb(b)); loop { invariant 0 <= i and i <= 3; decreases 3 - i; } step(); step(); fold(bb(b)); '+E),
'outer':('renew_outer(b); int d = b->p == q; return d;','owns outer2(b);','step(); unfold(outer2(b)); unfold(outer(b)); step(); step(); fold(outer(b)); fold(outer2(b)); '+E),
'outerw':('renew_outer(b); int d = b->p == q; return d;','owns outer2(b);','step(); step(); with (outer2(b)) { with (outer(b)) { step(); } } '+E),
'wrap':('renew(b); wrap(b); int d = b->p == q; return d;','consumes bb(b); produces outer2(b);','step(); step(); unfold(outer2(b)); unfold(outer(b)); step(); step(); fold(outer(b)); fold(outer2(b)); '+E),
'hide':('hide(b); show(b); int d = b->p == q; return d;','owns bb(b);',''),
'move':('renew(b); move(b, c); return c->p == q;','consumes bb(b); consumes c->p; produces bb(c); produces b->p;',''),
'move0':('move(b, c); return c->p == q;','consumes bb(b); consumes c->p; produces bb(c); produces b->p;',''),
'other':('int x = 0; renew(b); other(&x); return b->p == q;','owns bb(b);',''),
'peek':('renew(b); int *r = peek(b); return r == q;','owns bb(b);',''),
'peekeq':('renew(b); int *r = peekeq(b); return r == q;','owns bb(b);',''),
'store':('renew(b); g[0] = b->p; int d = g[0] == q; return d;','owns bb(b); owns g[0..1];',''),
'storecall':('int x = 0; renew(b); g[0] = b->p; other(&x); return g[0] == q;','owns bb(b); owns g[0..1];',''),
'old':('int *o = b->p; renew(b); return b->p == o;','owns bb(b);',''),
'oldg':('g[0] = b->p; renew(b); return g[0] == b->p;','owns bb(b); owns g[0..1];',''),
'old_with':('int *o = b->p; renew(b); int d = b->p == o; return d;','owns bb(b);',''),
'old_open':('int *o = b->p; renew_open(b); return b->p == o;',OP,''),
'old_loop':('int *o = b->p; int i = 0; while (i < 3) { renew(b); i = i + 1; } return b->p == o;','owns bb(b);','step_until(loop(0).entry); loop { invariant 0 <= i and i <= 3; decreases 3 - i; } '+E),
'old_two':('renew(b); int *o = b->p; renew(b); return b->p == o;','owns bb(b);',''),
'old_peek':('int *o = b->p; renew(b); int *r = peek(b); return r == o;','owns bb(b);',''),
'old_fill':('int *o = b->p; free(b->p); fill(b); return b->p == o;','owns bb(b);','step(); step(); unfold(bb(b)); step(); step(); '+E),
'old_hid':('renew(b); int *o = b->p; hide(b); show(b); return b->p == o;','owns bb(b);',''),
'old_if':('int *o = b->p; if (k) { renew(b); } return b->p == o;','owns bb(b);',''),
'leak':('leak(b); return b->p == q;','owns b->p;',''),
'ne':('renew(b); if (q != b->p) { return 1; } return 0;','owns bb(b);',''),
'tern':('renew(b); return q == b->p ? 1 : 0;','owns bb(b);',''),
'and':('renew(b); if (k && q == b->p) { return 1; } return 0;','owns bb(b);',''),
'cast':('renew(b); return (void *)b->p == (void *)q;','owns bb(b);',''),
'voidp':('renew(b); void *r = b->p; return r == (void *)q;','owns bb(b);',''),
'plus':('renew(b); int *r = b->p + 1; return r == q;','owns bb(b);',''),
'uint':('renew(b); unsigned long r = (unsigned long)b->p; return (int *)r == q;','owns bb(b);',''),
'free1':('renew(b); free(b->p); b->p = malloc(4); if (b->p == 0) { b->p = q; return 0; } return b->p == q;','consumes bb(b); owns b->p; ','PROOFNONE'),
}
# correct: nothing new can be the pointer compared
C={
'c_kept':('renew(c); return b->p == q;','owns bb(b); owns bb(c);'),
'c_keptplain':('renew(c); return b->p == q;','owns b->p; owns bb(c);'),
'c_old':('int *o = b->p; renew(b); return o == q;','owns bb(b);'),
'c_before':('int d = b->p == q; renew(b); return d;','owns bb(b);'),
'c_arg':('renew(b); return s == q;','owns bb(b);'),
'c_noalloc':('int x = 0; other(&x); return b->p == q;','owns bb(b);'),
'c_null':('renew(b); return b->p == 0;','owns bb(b);'),
'c_keptwith':('renew(c); int d = b->p == q; return d;','owns bb(b); owns bb(c);'),
'c_keptcopy':('int *o = b->p; int x = 0; renew(c); other(&x); return o == q;','owns bb(b); owns bb(c);'),
'c_keptview':('renew(c); return b->p == q;','views b->p; owns bb(c);'),
'c_keptloop':('int i = 0; while (i < 3) { renew(c); i = i + 1; } return b->p == q;','owns bb(b); owns bb(c);'),
'c_keptloopp':('int i = 0; while (i < 3) { renew(c); i = i + 1; } return b->p == q;','owns b->p; owns bb(c);'),
'c_ownp':('renew(c); int *o = s; if (k) { o = q; } return o == q;','owns bb(c);'),
'c_self':('renew(b); int *r = b->p; return r == b->p;','owns bb(b);'),
}
def w(n,body,ow,pr):
    open(n+'.c','w').write('#include <stdlib.h>\n'+H+'int f(struct box *b, struct box *c, int **g, int *q, int *s, int k) { int v = 0; %s }\n'%body)
    p=' by { %s }'%pr if pr else ''
    open(n+'.click','w').write(f'verifying "{n}.c";\n{R}int32 f(struct box* b, struct box* c, int32** g, int32* q, int32* s, int32 k) {{ {ow} ensures result == 0 or result == 1; }}{p}\n')
def fix(p):
    if p.startswith('loop {'): return 'step_until(loop(0).entry); '+p
    return 'step(); '+p if p and not p.startswith('step_until') else p
for n,(b,o,p) in P.items():
    if p=='PROOFNONE': continue
    p=fix(p); w(n+'_S',b,o,p); w(n+'_V',b,o+' views q[0..1];',p)
for n,(b,o) in C.items():
    pr='step_until(loop(0).entry); loop { invariant 0 <= i and i <= 3; decreases 3 - i; } '+E if 'while' in b else ('step(); step(); step(); '+W+E if n=='c_keptwith' else '')
    w(n,b,o,pr)
