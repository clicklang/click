# families of field resources and a library of callees with verified bodies
CS='''#include <stdlib.h>
struct n { int v; int w; };
struct o { struct n *p; struct n *b; int k; };
'''
BL=lambda x:f'owns *({x}); owns allocation({x}, 8); fact aligned({x}, 4);'
import itertools
_c=itertools.count()
bn=lambda:f'm{next(_c)}'
class F: pass
Fs={}
fe=lambda g,q:f'{g}.q == {q}'
def reg(name,res,opn,ref,opt=0,ens=fe,fld='q',req='',opk=None):
    """opn(h,o,cont): proof that opens h and goes on with cont('full'|'empty'); ref(h,o,q): folds h back, q=='0' if empty"""
    f=F(); f.name=name; f.res=res; f.opn=opn; f.ref=ref; f.opt=opt; f.ens=ens; f.fld=fld; f.req=req; f.opk=opk or opn; Fs[name]=f
uf=lambda h,o,k:f'let {{}} = unfold({h}); '+k('full')
rf=lambda h,o,q:f'let {h} = fold(held({o}), {{ q: {o}->p }});'
FL='owns *o; '+BL('o->p')+' fact o->p == q; fact q != 0;'
reg('flat',f'resource held(o: struct o*) {{ field q: struct n*; {FL} }}',uf,rf)
reg('own',f'resource held(o: struct o*) {{ field q: struct n*; owns allocation(o, sizeof(struct o)); {FL} }}',uf,rf)
reg('val',f'resource held(o: struct o*) {{ field q: struct n*; field v: int32; {FL} fact o->p->v == v; }}',uf,lambda h,o,q:f'let {h} = fold(held({o}), {{ q: {o}->p, v: {o}->p->v }});')
reg('nest',f'resource in0(o: struct o*) {{ field q: struct n*; {FL} }}\nresource held(o: struct o*) {{ field q: struct n*; owns c: in0(o); fact c.q == q; }}',
  lambda h,o,k:f'let {{ c: {h}c }} = unfold({h}); let {{}} = unfold({h}c); '+k('full'),lambda h,o,q:f'let {h}c = fold(in0({o}), {{ q: {o}->p }}); let {h} = fold(held({o}), {{ q: {o}->p, c: {h}c }});')
# block in a named child of its own; the owner struct outside it
reg('kid',f'resource blk(x: struct n*) {{ field v: int32; {BL("x")} fact x->v == v; }}\nresource held(o: struct o*) {{ field q: struct n*; field v: int32; owns *o; fact o->p == q; fact q != 0; owns c: blk(o->p); fact c.v == v; }}',
  lambda h,o,k:f'let {{ c: {h}c }} = unfold({h}); let {{}} = unfold({h}c); '+k('full'),lambda h,o,q:f'let {h}c = fold(blk({o}->p), {{ v: {o}->p->v }}); let {h} = fold(held({o}), {{ q: {o}->p, v: {o}->p->v, c: {h}c }});')
reg('guard',f'resource held(o: struct o*) {{ field q: struct n*; if o != 0 {{ {FL} }} }}',uf,rf,req='requires o != 0;')
MB=f'resource mb(x: struct n*) {{ if x != 0 {{ {BL("x")} }} }}\n'
reg('opt',MB+'resource held(o: struct o*) { field q: struct n*; owns *o; fact o->p == q; owns mb(o->p); }',
  lambda h,o,k:f'let {{}} = unfold({h}); if {o}->p == 0 {{ unfold(mb({o}->p)); {k("empty")} }} else {{ unfold(mb({o}->p)); {k("full")} }}',lambda h,o,q:f'fold(mb({o}->p)); let {h} = fold(held({o}), {{ q: {o}->p }});',1,opk=lambda h,o,k:f'let {{}} = unfold({h}); unfold(mb({o}->p)); '+k('full'))
MF=f'resource mb(x: struct n*) {{ field z: struct n*; if x != 0 {{ {BL("x")} fact z == x; }} }}\n'
reg('optn',MF+'resource held(o: struct o*) { field q: struct n*; owns *o; fact o->p == q; owns c: mb(o->p); fact c.z == q; }',
  lambda h,o,k:f'let {{ c: {h}c }} = unfold({h}); if {o}->p == 0 {{ let {{}} = unfold({h}c); {k("empty")} }} else {{ let {{}} = unfold({h}c); {k("full")} }}',lambda h,o,q:f'let {h}c = fold(mb({o}->p), {{ z: {o}->p }}); let {h} = fold(held({o}), {{ q: {o}->p, c: {h}c }});',1,opk=lambda h,o,k:f'let {{ c: {h}c }} = unfold({h}); let {{}} = unfold({h}c); '+k('full'))
PAY=f'resource pay(k: int32, x: struct n*) {{ if k != 0 {{ {BL("x")} }} }}\n'
reg('flag',PAY+'resource held(o: struct o*) { field q: struct n*; owns *o; fact o->p == q; fact q != 0; owns pay(o->k, o->p); }',
  lambda h,o,k:f'let {{}} = unfold({h}); if {o}->k == 0 {{ unfold(pay({o}->k, {o}->p)); {k("empty")} }} else {{ unfold(pay({o}->k, {o}->p)); {k("full")} }}',lambda h,o,q:f'fold(pay({o}->k, {o}->p)); let {h} = fold(held({o}), {{ q: {o}->p }});',3,opk=lambda h,o,k:f'let {{}} = unfold({h}); unfold(pay({o}->k, {o}->p)); '+k('full'))
reg('match',f'spec enum St {{ Empty, Full(struct n*) }}\nresource held(o: struct o*) {{ field m: St; match m {{ St::Empty => {{ owns *o; fact o->p == 0; }}, St::Full(q) => {{ owns *o; fact o->p == q; fact q != 0; {BL("o->p")} }}, }} }}',
  lambda h,o,k:f'match {h}.m {{ St::Empty => {{ let {{}} = unfold({h}); {k("empty")} }}, St::Full({bn()}) => {{ let {{}} = unfold({h}); {k("full")} }}, }}',
  lambda h,o,q:f'let {h} = fold(held({o}), {{ m: '+('St::Empty' if q=='0' else f'St::Full({o}->p)' if q=='p' else f'St::Full({q})')+' });',2,lambda g,q:f'{g}.m == '+('St::Empty' if q=='0' else f'St::Full({q})'),fld='m',opk=lambda h,o,k:f'match {h}.m {{ St::Empty => {{ let {{}} = unfold({h}); close(); }}, St::Full({bn()}) => {{ let {{}} = unfold({h}); {k("full")} }}, }}')
Q='requires q != 0; consumes *q; consumes allocation(q, 8);'
X='step_until(function.exit);'
def callee(f,n,cs):
    """C text, click text for helper n of family f; cs = contract style: f(ield) c(ell) b(oth)"""
    j=' '.join
    E=lambda q,o='o',g='g':j((['ensures '+f.ens(g,q)+';'] if cs in 'fb' else [])+([f'ensures {o}->p == {q};'] if cs in 'cb' else []))
    K=lambda h='h',o='o':j(([f'ensures {h}.{f.fld} == old({h}.{f.fld});'] if cs in 'fb' else [])+([f'ensures {o}->p == old({o}->p);'] if cs in 'cb' else []))
    FK=' ensures o->k != 0;' if f.opt==3 else ''; FO=' ensures o->k == old(o->k);' if f.opt==3 else ''
    w=lambda c,r:lambda s:c.replace('@',r(s))
    O=lambda q0,g,q=None,kn=0:(f.opk if kn else f.opn)('h','o',lambda s:f'{X} '+(f.ref(g,'o',(q if q else ('p' if s=="full" else '0'))) if g else '')+' close();')
    QQ=Q
    NP=(lambda h,o:f'requires {h}.q != 0;') if f.opt==1 and cs=='f' else (lambda h,o:f'requires {o}->p != 0;') if f.opt in(1,2) else (lambda h,o:f'requires {o}->k != 0;') if f.opt==3 else (lambda h,o:'')
    FR='free(o->p);' if f.opt!=3 else 'if (o->k) free(o->p);'
    if n=='set':
        c=f'{FR} o->p = q;'+(' o->k = 1;' if f.opt==3 else '')
        return f'void set(struct o *o, struct n *q) {{ {c} }}',f'void set(struct o* o, struct n* q) {{ {f.req} consumes h: held(o); {QQ} produces g: held(o); {E("q")}{FK} }} by {{ {O("p","g","q")} }}'
    if n=='look':
        return 'int look(struct o *o) { return o->k; }',f'int32 look(struct o* o) {{ {f.req} owns h: held(o); {K()}{FO} }} by {{ {O("p","h")} }}'
    if n=='put':
        return 'void put(struct o *o, int x) { o->p->v = x; }',f'void put(struct o* o, int32 x) {{ {f.req} owns h: held(o); {NP("h","o")} {K()}{FO} }} by {{ {O("p","h",kn=1)} }}'
    if n=='get':
        return 'struct n *get(struct o *o) { return o->p; }',f'struct n* get(struct o* o) {{ {f.req} owns h: held(o); ensures result == o->p; {K()}{FO} }} by {{ {O("p","h")} }}'
    if n=='drop':
        return f'void drop(struct o *o) {{ {FR} }}',f'void drop(struct o* o) {{ {f.req} consumes h: held(o); produces *o; {"produces allocation(o, sizeof(struct o));" if f.name=="own" else ""} }} by {{ {O("p",None)} }}'
    if n=='xch':
        return 'struct n *xch(struct o *o, struct n *q) { struct n *r = o->p; o->p = q; return r; }',f'struct n* xch(struct o* o, struct n* q) {{ {f.req} consumes h: held(o); {NP("h","o")} {QQ} produces g: held(o); {E("q")}{FO} ensures result == old(o->p); ensures result != 0; ensures aligned(result, 4); produces *result; produces allocation(result, 8); }} by {{ {O("p","g","q",kn=1)} }}'
    if n=='reset':
        return 'void reset(struct o *o) { free(o->p); o->p = 0; }',f'void reset(struct o* o) {{ consumes h: held(o); produces g: held(o); {E("0")} }} by {{ {O("p","g","0")} }}'
    if n=='take':
        return 'struct n *take(struct o *o) { struct n *r = o->p; o->p = 0; return r; }',f'struct n* take(struct o* o) {{ {f.req} consumes h: held(o); {NP("h","o")} produces g: held(o); {E("0")} ensures result == old(o->p); ensures result != 0; ensures aligned(result, 4); produces *result; produces allocation(result, 8); }} by {{ {O("p","g","0",kn=1)} }}'
    if n=='swap':
        return 'void swap(struct o *o, struct o *u) { struct n *r = o->p; o->p = u->p; u->p = r; }',f'void swap(struct o* o, struct o* u) {{ {f.req} {f.req.replace("o !=","u !=")} consumes h: held(o); consumes e: held(u); {NP("h","o")} {NP("e","u")} produces g: held(o); produces d: held(u); {" ".join((["ensures g.%s == old(e.%s); ensures d.%s == old(h.%s);"%((f.fld,)*4)] if cs in "fb" else [])+(["ensures o->p == old(u->p); ensures u->p == old(o->p);"] if cs in "cb" else []))}{" ensures o->k != 0; ensures u->k != 0;" if f.opt==3 else ""} }} by {{ {f.opk("h","o",lambda s:f.opk("e","u",lambda s2:X+" "+f.ref("g","o","p")+" "+f.ref("d","u","p")+" close();"))} }}'
NAMES=['set','look','put','get','drop','xch','reset','take','swap']

# helpers on loose blocks held through a field resource of their own
BLK=f'resource bk(x: struct n*) {{ field v: int32; {BL("x")} fact x->v == v; fact x != 0; }}\n'
fb=lambda x:f'let b{x} = fold(bk({x}), {{ v: {x}->v }}); '
ub=lambda x:f'let {{}} = unfold(b{x}); '
EX={
'fin':('void fin(struct n *x) { free(x); }','void fin(struct n* x) { consumes h: bk(x); } by { let {} = unfold(h); step_until(function.exit); close(); }'),
'tidy':('int tidy(int *z, struct n *x) { int r = *z; free(x); return r; }','int32 tidy(int32* z, struct n* x) { views *z; consumes h: bk(x); } by { let {} = unfold(h); step_until(function.exit); close(); }'),
'tidyk':('int tidyk(struct o *o, struct n *x) { int r = o->k; free(x); return r; }','int32 tidyk(struct o* o, struct n* x) { views o->k; consumes h: bk(x); } by { let {} = unfold(h); step_until(function.exit); close(); }'),
'pick':('struct n *pick(struct n *x, struct n *y) { free(x); return y; }','struct n* pick(struct n* x, struct n* y) { consumes h: bk(x); consumes e: bk(y); produces g: bk(y); ensures result == y; } by { let {} = unfold(h); let {} = unfold(e); step_until(function.exit); let g = fold(bk(y), { v: y->v }); close(); }'),
'puto':('void puto(struct o *o, struct n *y) { o->p = y; }','void puto(struct o* o, struct n* y) { owns *o; ensures o->p == y; ensures o->k == old(o->k); }'),
'val':('int val(struct n *x) { return x->v; }','int32 val(struct n* x) { owns h: bk(x); ensures h.v == old(h.v); ensures result == h.v; } by { let {} = unfold(h); step_until(function.exit); let h = fold(bk(x), { v: x->v }); close(); }'),
}
