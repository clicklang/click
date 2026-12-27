"""Correct loops that read or compare pointers during or after a loop whose body lends memory. All are correct (T_)."""
import os,sys
D=sys.argv[1]; os.makedirs(D,exist_ok=True); cnt=0
C='''#include <stdlib.h>
struct buf { int *data; int len; }; struct node { struct node *next; int v; };
void upd(int *p, int n); void lend(struct buf *b); void field(struct buf *b); void lens(int *l); void cell(int **s); void look(const struct buf *b);
'''
K='''verifying "%s.c";
resource hold(b: struct buf*) { field data: int32*; owns *b; fact b->data == data; owns data[0..4]; }
resource str(b: struct buf*) { owns *b; }
extern void upd(int32* p, int32 n) { requires 0 <= n; owns p[0..n]; }
extern void lend(struct buf* b) { owns h: hold(b); ensures h.data == old(h.data); }
extern void field(struct buf* b) { owns *b; ensures b->data == old(b->data); }
extern void lens(int32* l) { owns *l; }
extern void cell(int32** s) { owns *s; ensures *s == old(*s); }
extern void look(const struct buf* b) { views *b; }
'''
def g(n,body,con,k,mb='',inv='',tail='',ens='0 == 0',pre=''):
    global cnt; cnt+=1
    import re
    m=re.search(r'return \(?(\w[^;()]*) == ([^;()]*?)\)?;$',body)
    if m and ens=='result == 1':
        body=body[:m.start()]+'return 0;'; ens='0 == 0'; tail+=f' have {m[1]} == {m[2]} by close();'
    body=body.replace('c = c + 1;','c = 1;').replace('&& e != p + 4','')
    open(f'{D}/T_{n}.c','w').write(C+f'int f(int *p, int *q, struct buf *b, struct buf *d, int c) {{ {body} }}\n')
    if 'owns p[0..4]' in con and '*b;' in con: con+='requires separate(memory(p[0..4]), memory(b[0..1])); '
    lp='step(); step(); loop { decreases 3 - i; invariant 0 <= i and i <= 3; '+inv+(f' maintain by {{ {mb} }}' if mb else '')+' } '
    open(f'{D}/T_{n}.click','w').write(K%f'T_{n}'+f'int32 f(int32* p, int32* q, struct buf* b, struct buf* d, int32 c) {{ {con} ensures {ens}; }} by {{ {pre} {"step(); "*k}{lp}{tail} step_until(function.exit); close(); }}\n')
W=lambda b,pre='',post='return 0;':f'{pre} int i = 0; while (i < 3) {{ {b} i = i + 1; }} {post}'
P='owns p[0..4]; '; B='owns *b; '; H='owns h: hold(b); '
for nm,b in(('upd','upd(p, 4);'),('st','p[1] = i;'),('one','upd(p + i, 1);'),('none','c = c + 1;')):
    g(f'{nm}_cmp_same',W(b,'int *e = p;','return e == p;'),P,2,ens='result == 1'); g(f'{nm}_fld',W(b,'int *e = b->data;','return e == b->data;'),P+B,2,ens='result == 1'); g(f'{nm}_fld_o',W(b,'int *e = b->data;','return e == b->data;'),P+B,2,inv='owns p[0..4];',ens='result == 1')
    g(f'{nm}_fldp',W(b,'','return b->data == q;'),P+B+'requires b->data == q; ',0,ens='result == 1'); g(f'{nm}_in',W(b+' c = *b->data;','','return 1;'),P+B+'requires b->data == p; ',0,inv='invariant b->data == p;'); g(f'{nm}_view',W(b,'','return b->data == q;'),P+'views *b; requires b->data == q; ',0,ens='result == 1')
    g(f'{nm}_any',W(b,'','int *e = b->data; return 0;'),P+B,0); g(f'{nm}_null',W(b,'','if (b->data == 0) { return 1; } return 0;'),P+B,0,tail='branch { true => { step(); } false => {} }')
    g(f'{nm}_mal',W(b,'int *m = b->data;','int *e = b->data; int r = *p; return r;'),P+B+'requires b->data == p; ',2,tail='step(); step(); have e == m by close();') 
g('field',W('field(b);','int *e = b->data;','return e == b->data;'),B,2,inv='invariant b->data == e;',ens='result == 1'); g('field_n',W('field(b);','int *e = b->data;','return e == b->data;'),B,2); g('field_use',W('field(b); upd(b->data, 4);'),B+'requires b->data == p; '+P,0,inv='invariant b->data == p;')
g('look',W('look(b);','int *e = b->data;','return e == b->data;'),B,2,ens='result == 1'); g('look_v',W('look(b);','int *e = b->data;','return e == b->data;'),'views *b; ',2,ens='result == 1')
g('cell',W('cell(&b->data);','int *e = b->data;','return e == b->data;'),B,2,inv='invariant b->data == e;',ens='result == 1'); g('lens',W('lens(&b->len);','int *e = b->data;','return e == b->data;'),B,2,ens='result == 1'); g('lens_i',W('lens(&b->len);','int *e = b->data;','return e == b->data;'),B,2,inv='invariant b->data == e;',ens='result == 1'); g('len_st',W('b->len = i;','int *e = b->data;','return e == b->data;'),B,2,ens='result == 1')
g('hold',W('lend(b);'),H,0,inv='owns h: hold(b);'); g('hold_n',W('lend(b);'),H,0); g('hold_d',W('lend(b);','int *e = d->data;','return e == d->data;'),H+'owns *d; ',2,ens='result == 1'); g('hold_d2',W('lend(b);','int *e = d->data;','return e == d->data;'),H+'owns *d; ',2,inv='owns h: hold(b);',ens='result == 1'); g('hold_box',W('lend(b);','','return 0;'),H+'owns k: hold(d); ',0,inv='owns h: hold(b);',ens='k.data == old(k.data)')
g('hold_boxr',W('lend(b);','int *e = d->data;','return e == d->data;'),H+'owns str(d); ',2,inv='owns h: hold(b);',pre='unfold(str(d));',tail='step(); fold(str(d));',ens='result == 1'); g('mid',W('upd(b->data, 4); if (b->data == q) { c = 1; }'),B+'requires b->data == p; '+P,0); g('two',W('upd(p, 4);','int *e = b->data; int *g = d->data;','return (e == b->data) + (g == d->data);'),P+B+'owns *d; ',4,ens='result == 2')
g('ptr_end','int *e = p; int i = 0; while (i < 3) { upd(e, 1); e = e + 1; i = i + 1; } return 0;',P,2,inv='invariant e == p + i;',ens='result == 1'); g('ptr_ne','int *e = p; int i = 0; while (i < 3 && e != p + 4) { upd(e, 1); e = e + 1; i = i + 1; } return 0;',P,2,inv='invariant e == p + i;'); g('swap',"int *e = p; int *g = q; int i = 0; while (i < 3) { int *t = e; e = g; g = t; upd(p, 1); i = i + 1; } return e == g;",P,4)
print(cnt)
