H='import click::separation;\nverifying "%s.c";\n'
def w(n,decl,ct,pr,claims,body='*n = 2;'):
    for k,(ok,c) in enumerate(claims):
        f=f'{n}_{k}_{"ok" if ok else "BAD"}'
        open(f+'.c','w').write('void f(int *n, int *d, int *e, int *y) { '+body+' }\n')
        open(f+'.click','w').write(H%f+decl+f'\nvoid f(int32* n, int32* d, int32* e, int32* y) {{ {ct} ensures 0 == 0; }} by {{ {pr} have {c} by {{ close(); }} step_until(function.exit); close(); }}\n')
B='requires *n == 1; '
w('view','resource r(n: int32*, d: int32*, e: int32*) { owns *n; views e[0..*n]; owns d[0..*n]; }','owns r(n, d, e); consumes d[1..2]; views e[0..2]; '+B,'unfold(r(n, d, e)); step(); fold(r(n, d, e));',
 [(1,'contains(memory(*n) * memory(e[0..*n]) * memory(d[0..*n]), r(n, d, e))'),(0,'contains(memory(*n) * memory(d[0..*n]), r(n, d, e))'),(0,'contains(memory(*n) * memory(e[0..*n]), r(n, d, e))'),(0,'contains(memory(d[0..*n]), r(n, d, e))'),(0,'contains(memory(*n) * memory(e[0..1]) * memory(d[0..1]), r(n, d, e))')])
w('kid','resource s(n: int32*, d: int32*) { owns d[0..1]; }\nresource r(n: int32*, d: int32*, e: int32*) { owns *n; owns e[0..*n]; owns s(n, d); }','owns r(n, d, e); consumes e[1..2]; '+B,'unfold(r(n, d, e)); step(); fold(r(n, d, e));',
 [(1,'contains(memory(*n) * memory(e[0..*n]) * s(n, d), r(n, d, e))'),(0,'contains(memory(*n) * memory(e[0..*n]), r(n, d, e))')])
w('named','resource s(n: int32*, d: int32*) { field t: int32; owns d[0..1]; }\nresource r(n: int32*, d: int32*, e: int32*) { field t: int32; owns *n; owns e[0..*n]; owns inner: s(n, d); fact inner.t == t; }','owns v: r(n, d, e); consumes e[1..2]; '+B,'let { inner: c } = unfold(v); step(); fold(v);',
 [(0,'contains(memory(*n) * memory(e[0..*n]), v)'),(0,'contains(memory(*n) * memory(e[0..*n]) * memory(d[0..1]), v)')])
w('arm','spec enum Kind { Small, Big }\nresource r(n: int32*, d: int32*, e: int32*) { field k: Kind; match k { Kind::Small => { owns *n; owns d[0..*n]; owns e[0..1]; }, Kind::Big => { owns *n; owns d[0..*n]; owns e[0..2]; }, } }','owns v: r(n, d, e); consumes d[1..2]; requires v.k == Kind::Small; '+B,'unfold(v); step(); fold(v);',
 [(1,'contains(memory(*n) * memory(d[0..*n]) * memory(e[0..1]), v)'),(0,'contains(memory(*n) * memory(d[0..*n]), v)'),(0,'contains(memory(d[0..*n]) * memory(e[0..1]), v)')])
w('guard','resource r(n: int32*, d: int32*, e: int32*) { owns n[0..2]; owns e[0..1]; forall (k: int32) where 0 <= k and k < 2 { if n[k] == 2 { owns d[k..k + 1]; } } }','owns r(n, d, e); consumes d[0..1]; requires n[0] == 1; requires n[1] == 1;','unfold(r(n, d, e)); step(); fold(r(n, d, e)[0]); fold(r(n, d, e));',
 [(0,'contains(memory(n[0..2]) * memory(e[0..1]), r(n, d, e))'),(1,'contains(memory(n[0..2]) * memory(e[0..1]) * memory(d[0..2]), r(n, d, e))')])
