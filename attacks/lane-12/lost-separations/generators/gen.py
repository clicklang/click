import os,shutil
ST={
'node':'struct node { int value; struct node *next; };\n',
'dn':'struct dn { int value; struct dn *prev; struct dn *next; };\n',
'tn':'struct tn { int value; struct tn *left; struct tn *right; };\n',
'vec':'struct vec { int *data; int len; int cap; };\n',
'ring':'struct ring { int *data; int head; int tail; int cap; };\n',
'arena':'struct arena { unsigned char *base; int used; int cap; };\n',
'box':'struct vec { int *data; int len; int cap; };\nstruct box { int tag; struct vec *v; };\n',
'rec':'struct rec { int len; int *data; struct rec *next; };\n',
}
L="List<int32>"
def m(p,ty,body,extra=''): return p
R={}
# name: (struct key, decl, ctype, clicktype, extra params, resource call(args with {p}), instance?)
def add(n,st,decl,ty,call,inst): R[n]=(st,decl,ty,call,inst)
def matchlist(nm,ty,own,tailcall,params='',ex=''):
    return f"resource {nm}(p: {ty}*{params}) {{\n    field items: {L};\n    match items {{\n        List::Nil => {{ fact p == 0; }},\n        List::Cons(value, rest) => {{ {own} owns tail: {tailcall}; fact p != 0; {ex}fact tail.items == rest; }},\n    }}\n}}\n"
add('slist','node',"resource slist(p: struct node*) { if p != 0 { owns *p; owns slist(p->next); } }\n",'struct node','slist({p})',0)
add('slist_split','node',"resource slist(p: struct node*) { if p != 0 { owns p->value; owns p->next; owns slist(p->next); } }\n",'struct node','slist({p})',0)
add('slist_f','node',matchlist('list_at','struct node','owns *p;','list_at(p->next)',ex='fact p->value == value; '),'struct node','list_at({p})',1)
add('slist_f_split','node',matchlist('list_at','struct node','owns p->next; owns p->value;','list_at(p->next)',ex='fact p->value == value; '),'struct node','list_at({p})',1)
add('dlist','dn',"resource dl(p: struct dn*, before: struct dn*) { if p != 0 { owns *p; owns dl(p->next, p); fact p->prev == before; } }\n",'struct dn','dl({p}, {p}0)',0)
add('dlist_f','dn',matchlist('dlf','struct dn','owns *p;','dlf(p->next, p)',', before: struct dn*','fact p->value == value; fact p->prev == before; '),'struct dn','dlf({p}, {p}0)',1)
add('tree','tn',"resource tree(p: struct tn*) { if p != 0 { owns *p; owns tree(p->left); owns tree(p->right); } }\n",'struct tn','tree({p})',0)
add('tree_f','tn',"spec enum Shape { Leaf, Fork(Shape, int32, Shape), }\nresource treef(p: struct tn*) {\n    field shape: Shape;\n    match shape {\n        Shape::Leaf => { fact p == 0; },\n        Shape::Fork(a, v, b) => { owns *p; owns l: treef(p->left); owns r: treef(p->right); fact p != 0; fact p->value == v; fact l.shape == a; fact r.shape == b; },\n    }\n}\n",'struct tn','treef({p})',1)
VF="fact 0 <= p->len; fact p->len <= p->cap; fact p->cap <= 1000; "
add('vec','vec',"resource vec(p: struct vec*) { owns *p; owns p->data[0..p->cap]; "+VF+"}\n",'struct vec','vec({p})',0)
add('vec_f','vec',"resource vecf(p: struct vec*) { field len: int32; owns *p; owns p->data[0..p->cap]; fact p->len == len; "+VF+"}\n",'struct vec','vecf({p})',1)
add('vec_split_f','vec',"resource vecf(p: struct vec*) { field len: int32; owns p->data; owns p->len; owns p->cap; owns p->data[0..p->cap]; fact p->len == len; "+VF+"}\n",'struct vec','vecf({p})',1)
add('vec_len_f','vec',"resource vecf(p: struct vec*) { field len: int32; owns *p; owns p->data[0..p->len]; fact p->len == len; "+VF+"}\n",'struct vec','vecf({p})',1)
RF="fact 0 <= p->head; fact p->head < p->cap; fact 0 <= p->tail; fact p->tail < p->cap; fact p->cap <= 1000; "
add('ring','ring',"resource ring(p: struct ring*) { owns *p; owns p->data[0..p->cap]; "+RF+"}\n",'struct ring','ring({p})',0)
add('ring_f','ring',"resource ringf(p: struct ring*) { field head: int32; field tail: int32; owns *p; owns p->data[0..p->cap]; fact p->head == head; fact p->tail == tail; "+RF+"}\n",'struct ring','ringf({p})',1)
AF="fact 0 <= p->used; fact p->used <= p->cap; fact p->cap <= 1000; "
add('arena','arena',"resource arena(p: struct arena*) { owns *p; owns p->base[0..p->cap]; "+AF+"}\n",'struct arena','arena({p})',0)
add('arena_f','arena',"resource arenaf(p: struct arena*) { field used: int32; owns *p; owns p->base[0..p->cap]; fact p->used == used; "+AF+"}\n",'struct arena','arenaf({p})',1)
add('box','box',"resource vec(p: struct vec*) { owns *p; owns p->data[0..p->cap]; }\nresource box(p: struct box*) { owns *p; owns vec(p->v); }\n",'struct box','box({p})',0)
add('box_f','box',"resource vecf(p: struct vec*) { field len: int32; owns *p; owns p->data[0..p->cap]; fact p->len == len; }\nresource boxf(p: struct box*) { field size: int32; owns *p; owns inner: vecf(p->v); fact inner.len == size; }\n",'struct box','boxf({p})',1)
add('box_mix','box',"resource vecf(p: struct vec*) { field len: int32; owns *p; owns p->data[0..p->cap]; fact p->len == len; }\nresource boxm(p: struct box*) { owns *p; owns inner: vecf(p->v); }\n",'struct box','boxm({p})',0)
add('box_mix2','box',"resource vec(p: struct vec*) { owns *p; owns p->data[0..p->cap]; }\nresource boxn(p: struct box*) { field tag: int32; owns *p; owns vec(p->v); fact p->tag == tag; }\n",'struct box','boxn({p})',1)
add('recs','rec',"resource recs(p: struct rec*) { if p != 0 { owns *p; owns p->data[0..p->len]; owns recs(p->next); } }\n",'struct rec','recs({p})',0)
add('recs_f','rec',matchlist('recsf','struct rec','owns *p; owns p->data[0..p->len];','recsf(p->next)',ex='fact p->len == value; '),'struct rec','recsf({p})',1)
add('opt','vec',"resource opt(p: struct vec*) { owns *p; owns optbuf(p->data, p->len); }\nresource optbuf(d: int32*, n: int32) { if d != 0 { owns d[0..n]; } }\n",'struct vec','opt({p})',0)
add('opt_f','vec',"resource optbuf(d: int32*, n: int32) { if d != 0 { owns d[0..n]; } }\nresource optf(p: struct vec*) { field len: int32; owns *p; owns optbuf(p->data, p->len); fact p->len == len; }\n",'struct vec','optf({p})',1)
add('fixed_f','vec',"resource fixedf(p: struct vec*) { field len: int32; owns *p; owns p->data[0..4]; fact p->len == len; }\n",'struct vec','fixedf({p})',1)
add('cell_f','node',"resource cellf(p: struct node*) { field v: int32; owns *p; fact p->value == v; }\n",'struct node','cellf({p})',1)
add('lens_f','vec',"resource lensf(p: struct vec*) { field len: int32; owns *p; owns p->data[0..len]; fact p->len == len; fact 0 <= len; }\n",'struct vec','lensf({p})',1)
H="void touch(int *q) { *q = 5; }\n"
HK="void touch(int32* q) { owns *q; } by { step_until(function.exit); close(); }\n"
X="    step_until(function.exit);\n    close();\n"
# scenario: (C body, contract lines, proof, helpers?)  {r}=resource ref, {o}=owned clause body
def scen(r,o,ty,call,inst):
    q=f"separate({r}, memory(*q))"; z=f"separate({r}, memory(*z))"
    e=f"separate(at(function.entry, {r}), memory(*q))"
    h=lambda s:f"    have {s} by {{ close(); }}\n"
    own=f"    owns {o};\n    owns *q;\n"; rz=own+f"    requires {z};\n"
    st="    step();\n"
    look=f"int look({ty} *p) {{ return 1; }}\n"; lookk=f"int32 look({ty}* p) {{ views {o.replace('l: ','l: ')}; }} by {{ step_until(function.exit); close(); }}\n".replace('(p, 0)','(p, 0)')
    eat=f"void eat({ty} *p) {{ }}\n"; eatk=f"void eat({ty}* p) {{ consumes {o}; }} by {{ step_until(function.exit); close(); }}\n"
    LOOP="    int i = 0;\n    while (i < 3) {\n        *q = i;\n        i = i + 1;\n    }\n"
    def lp(inv='',ow=''): return "    step_until(loop(0).entry);\n    loop {\n        invariant 0 <= i;\n        invariant i <= 3;\n"+inv+"        decreases 3 - i;\n        owns *q;\n"+ow+"    }\n"
    return {
    'entry':("    *q = 1;\n",own,h(q)+X),
    'carry':("    *q = 1;\n    *q = 2;\n",own,h(q)+st+h(q)+st+h(q)+X),
    'after':("    *q = 1;\n    *q = 2;\n",own,st+st+h(q)+X),
    'callfresh':(H,"    touch(q);\n",own,st+h(q)+X,HK),
    'callcarry':(H,"    touch(q);\n    touch(q);\n",own,h(q)+st+h(q)+st+h(q)+X,HK),
    'reqexit':("    *q = 1;\n    *q = 2;\n",rz+f"    ensures {z};\n",X),
    'reqcall':(H,"    touch(q);\n    *q = 1;\n    touch(q);\n",rz+f"    ensures {z};\n",X,HK),
    'exitq':("    *q = 1;\n",own+f"    ensures {q};\n",X),
    'loopq':(LOOP,own+f"    ensures {q};\n",h(q)+lp()+h(q)+X),
    'loopz':(LOOP,rz+f"    ensures {z};\n",lp()+h(z)+X),
    'loopinv':(LOOP,rz+f"    ensures {z};\n",lp(f"        invariant {z};\n")+X),
    'loopownz':(LOOP,rz+f"    ensures {z};\n",lp(f"        invariant {z};\n",f"        owns {o};\n")+X),
    'loopown':(LOOP,own+f"    ensures {q};\n",lp(f"        invariant {q};\n",f"        owns {o};\n")+X),
    'local':("    int t = 0;\n    t = k;\n    t = 3;\n    *q = t;\n",rz+f"    ensures {z};\n",st+h(z)+st+h(z)+st+h(z)+X),
    'branch':("    if (k) {\n        *q = 1;\n    } else {\n        *q = 2;\n    }\n",rz+f"    ensures {z};\n","    if k != 0 {\n        step_until(function.exit);\n        close();\n    } else {\n        step_until(function.exit);\n        close();\n    }\n"),
    'view':(look,"    look(n);\n    *q = 1;\n",rz+f"    ensures {z};\n",st+h(z)+X,lookk),
    'contains':("    *q = 1;\n    *q = 2;\n",own+f"    requires contains({r}, memory(*z));\n    ensures contains({r}, memory(*z));\n",X),
    'atentry':("    *q = 1;\n    *q = 2;\n",own,h(q)+st+st+h(e)+X),
    'eatlate':(H+eat,"    *q = 5;\n    eat(n);\n",own.replace(f"owns {o}",f"consumes {o}"),"    step_until(call(eat, 0).entry);\n    step_until(function.exit);\n"+h(f"separate(memory(*q), at(call(eat, 0).entry, {r}))")+"    close();\n",HK+eatk),
    'eatcarry':(H+eat,"    *q = 5;\n    eat(n);\n",own.replace(f"owns {o}",f"consumes {o}"),h(f"separate(memory(*q), {r})")+"    step_until(call(eat, 0).entry);\n"+h(f"separate(memory(*q), {r})")+"    step_until(function.exit);\n"+h(f"separate(memory(*q), at(call(eat, 0).entry, {r}))")+"    close();\n",HK+eatk),
    }
def fix(path):
    import re
    c=open(path+'.c').read(); k=open(path+'.click').read()
    if '0)' not in k or not re.search(r'dlf?\(\w, \w0\)',k): return
    for v in 'nmp':
        if re.search(r'dlf?\(%s, %s0\)'%(v,v),k):
            c=re.sub(r'struct dn \*%s\b(?!;)'%v,'struct dn *%s, struct dn *%s0'%(v,v),c)
            k=re.sub(r'(void|int32) (\w+)\(([^)]*)struct dn\* %s\b(?!0)'%v,r'\1 \2(\3struct dn* %s, struct dn* %s0'%(v,v),k)
    c=re.sub(r'\b(eat|give|bump|look)\(n\)',r'\1(n, n0)',c)
    open(path+'.c','w').write(c); open(path+'.click','w').write(k)
def emit(n,st,decl,ty,call,inst,only=None):
    c=call.format(p='n'); r='l' if inst else c; o=('l: ' if inst else '')+c
    for s,v in scen(r,o,ty,call,inst).items():
        if len(v)==5: hc,b,ct,pr,hk=v
        else: hc,hk='',''; b,ct,pr=v
        hk=hk.replace('('+'n)','(p)').replace('(n, 0)','(p, 0)') if 'look(' in hk or 'eat(' in hk else hk
        f=f'{n}__{s}'
        open(f'g/{f}.c','w').write(ST[st]+hc+f"void f({ty} *n, int *q, int *z, int k) {{\n{b}}}\n")
        open(f'g/{f}.click','w').write(f'import click::separation;\nverifying "{f}.c";\n{decl}{hk}void f({ty}* n, int32* q, int32* z, int32 k) {{\n{ct}}} by {{\n{pr}}}\n')
        fix(f'g/{f}')
    # two of them
    c2=call.format(p='m'); r2='l2' if inst else c2; o2=('l2: ' if inst else '')+c2; tw=f"separate({r}, {r2})"
    f=f'{n}__two'
    open(f'g/{f}.c','w').write(ST[st]+f"void f({ty} *n, {ty} *m, int *q) {{\n    *q = 1;\n    *q = 2;\n}}\n")
    open(f'g/{f}.click','w').write(f'import click::separation;\nverifying "{f}.c";\n{decl}void f({ty}* n, {ty}* m, int32* q) {{\n    owns {o};\n    owns {o2};\n    owns *q;\n    ensures {tw};\n}} by {{\n    have {tw} by {{ close(); }}\n    step();\n    have {tw} by {{ close(); }}\n{X}}}\n'); fix(f'g/{f}')
if __name__=='__main__':
    shutil.rmtree('g',ignore_errors=True); os.mkdir('g')
    for k,v in R.items(): emit(k,*v)
