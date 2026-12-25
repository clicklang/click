from gen import *
import sys
d='g2'
shutil.rmtree(d,ignore_errors=True); os.mkdir(d)
h=lambda s,i='    ':f"{i}have {s} by {{ close(); }}\n"
# payload write per resource
PAY={'vec':'n->len = 0;','vec_f':'n->len = 0;','vec_split_f':'n->len = 0;','ring':'n->tail = 0;','ring_f':'n->tail = 0;','arena':'n->used = 0;','arena_f':'n->used = 0;','box':'n->tag = 3;','box_f':'n->tag = 3;','box_mix':'n->tag = 3;','box_mix2':'n->tag = 3;','fixed_f':'n->len = 3;','cell_f':'n->value = 3;','slist':'n->value = 3;','slist_split':'n->value = 3;','tree':'n->value = 3;','dlist':'n->value = 3;','slist_f':'n->value = 3;','slist_f_split':'n->value = 3;','dlist_f':'n->value = 3;','tree_f':'n->value = 3;','recs':'n->next = n->next;','recs_f':None,'opt':'n->cap = 3;','opt_f':'n->cap = 3;','lens_f':'n->cap = 9;','vec_len_f':'n->cap = n->cap;'}
NEED={'vec':'n->cap >= 1'}
LISTS={'slist','slist_split','tree','dlist','recs'}
MATCH={'slist_f','slist_f_split','dlist_f','tree_f','recs_f'}
def wr(f,st,decl,ty,cbody,ct,pr,extra=''):
    open(f'{d}/{f}.c','w').write(ST[st]+extra[0]+f"void f({ty} *n, int *q, int *z) {{\n{cbody}}}\n")
    open(f'{d}/{f}.click','w').write(f'import click::separation;\nverifying "{f}.c";\n{decl}{extra[1]}void f({ty}* n, int32* q, int32* z) {{\n{ct}}} by {{\n{pr}}}\n')
    fix(f'{d}/{f}')
for n,(st,decl,ty,call,inst) in R.items():
    c=call.format(p='n'); r='l' if inst else c; o=('l: ' if inst else '')+c
    q=f"separate({r}, memory(*q))"; z=f"separate({r}, memory(*z))"; E=f"at(function.entry, {r})"
    eq=f"separate(memory(*q), {E})"; ez=f"separate({E}, memory(*z))"
    claims={
     'freshq':('',h(q),''), 'named':('',h(eq),''), 'provednamed':(h(q),h(eq),''), 'freshz':('',h(z),z), 'namedz':('',h(ez),z), 'exitnamed':('','','X'),
    }
    base=f"    owns {o};\n    owns *q;\n"+("    requires n != 0;\n" if n in LISTS|MATCH else '')
    modes={}
    def body(op,cl,w,steps):
        return op,cl,w,steps
    for tag,w in (('q','*q = 7;'),('p',PAY[n])):
        if not w: continue
        if n in MATCH:
            continue
        modes['refold_'+tag]=(f"    {w}\n    *q = 1;\n",f"    unfold({r});\n    step();\n    fold({r});\n")
        modes['with_'+tag]=(f"    {w}\n    *q = 1;\n",f"    with ({r}) {{\n        step();\n    }}\n")
    modes['openclose']=("    *q = 7;\n    *q = 1;\n",(f"    unfold({r});\n    fold({r});\n" if n not in MATCH else None))
    bi=call.format(p='p')
    bo=('m: ' if inst else '')+bi
    bump=(f"void bump({ty} *p) {{ }}\n",f"void bump({ty}* p) {{ owns {bo}; }} by {{ step_until(function.exit); close(); }}\n")
    give=(f"void give({ty} *p) {{ }}\n",f"void give({ty}* p) {{ consumes {bo}; produces {('m2: ' if inst else '')+bi}; }} by {{ step_until(function.exit); close(); }}\n")
    modes['callret']=("    bump(n);\n    *q = 1;\n","    step();\n",bump)
    FM={'vec_f':'len: 0','vec_split_f':'len: 0','ring_f':'head: l.head, tail: 0','arena_f':'used: 0','box_mix2':'tag: 3','fixed_f':'len: 3','cell_f':'v: 3'}
    if n in FM:
        modes.pop('refold_p',None); modes.pop('with_p',None)
        modes['newmodel']=(f"    {PAY[n]}\n    *q = 1;\n",f"    unfold(l);\n    step();\n    let l2 = fold({c}, {{ {FM[n]} }});\n")
    if n in MATCH:
        T=n=='tree_f'
        arm,nil,ob=(("Shape::Fork(a, v, b)","Shape::Leaf",'l.shape') if T else ("List::Cons(v, rest)","List::Nil",'l.items'))
        kids='let { l: t1, r: t2 } = unfold(l);' if T else 'let { tail: t1 } = unfold(l);'
        for tag,w,val in (('q','*q = 7;','v'),('p',PAY[n],'3')):
            if not w: continue
            mp=(f"shape: Shape::Fork(t1.shape, {val}, t2.shape), l: t1, r: t2" if T else f"items: List::Cons({val}, t1.items), tail: t1")
            modes['arm_'+tag]=(f"    {w}\n    *q = 1;\n",(f"    match {ob} {{\n        {nil} => {{ unfold(l); close(); }}\n        {arm} => {{\n",f"    {kids}\n    step();\n    let l2 = fold({c}, {{ {mp} }});\n"))
    for m,v in modes.items():
        if v[1] is None or (n=='box_mix' and (m[:4]=='refo' or m=='openclose')): continue
        if n=='dlist_f' and m=='callret': continue
        ex=v[2] if len(v)>2 else ('','')
        for cn,(pre,post,req) in claims.items():
            nm=m=='newmodel' or m.startswith('arm_')
            if nm:
                b2=base.replace(f"owns {o}",f"consumes {o};\n    produces l2: {c}")
                p2=post.replace(f'separate({r},','separate(l2,') if cn.startswith('fresh') else post
                op=v[1]; head=''; tail=''
                if isinstance(op,tuple): head,op=op; tail="        }\n    }\n"
                if cn=='provednamed' and head: head,pre=pre+head,''
                ct=b2+(f"    requires {z};\n" if req==z else '')+(f"    ensures {eq};\n" if req=='X' else '')
                wr(f'{n}__{m}__{cn}',st,decl,ty,v[0],ct,head+pre+op+p2+"    step();\n"+p2+X+tail,ex); continue
            ct=base+(f"    requires {z};\n" if req==z else '')+(f"    ensures {eq};\n" if req=='X' else '')
            wr(f'{n}__{m}__{cn}',st,decl,ty,v[0],ct,pre+v[1]+post+"    step();\n"+(post)+X,ex)
        # while open
        if m.startswith('with'):
            wr(f'{n}__{m}__inside',st,decl,ty,v[0],base,f"    with ({r}) {{\n        step();\n{h(eq,'        ')}    }}\n"+X,ex)
        if m.startswith('refold'):
            wr(f'{n}__{m}__inside',st,decl,ty,v[0],base,f"    unfold({r});\n    step();\n{h(eq)}    fold({r});\n"+X,ex)
