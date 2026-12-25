from gen import *
d='g3'
shutil.rmtree(d,ignore_errors=True); os.mkdir(d)
h=lambda s,i='    ':f"{i}have {s} by {{ close(); }}\n"
LISTS={'slist','slist_split','tree','dlist','recs'}; MATCH={'slist_f','slist_f_split','dlist_f','tree_f','recs_f'}
CHILD={'box_f':'inner','box_mix':'inner'}
def wr(f,st,decl,c,k):
    open(f'{d}/{f}.c','w').write(ST[st]+c); open(f'{d}/{f}.click','w').write(f'import click::separation;\nverifying "{f}.c";\n{decl}{k}'); fix(f'{d}/{f}')
def F(ty,cb,ct,pr,cp='int *q, int *z, int k',kp='int32* q, int32* z, int32 k'):
    return f"void f({ty} *n, {cp}) {{\n{cb}}}\n",f"void f({ty}* n, {kp}) {{\n{ct}}} by {{\n{pr}}}\n"
for n,(st,decl,ty,call,inst) in R.items():
    c=call.format(p='n'); r='l' if inst else c; o=('l: ' if inst else '')+c; E=f"at(function.entry, {r})"
    c2=call.format(p='m'); r2='l2' if inst else c2; o2=('l2: ' if inst else '')+c2; E2=f"at(function.entry, {r2})"
    nn="    requires n != 0;\n" if n in LISTS|MATCH else ''
    own=f"    owns {o};\n    owns *q;\n"; rz=own+f"    requires separate({r}, memory(*z));\n"
    q=f"separate({r}, memory(*q))"; z=f"separate({r}, memory(*z))"
    st1="    step();\n"
    J={}
    if n not in MATCH and n!='box_mix':
        J['derive']=("    *q = 1;\n    *q = 2;\n",rz+nn,f"    unfold({r});\n"+st1+f"    have separate(memory(n->{ 'data' if ty.endswith('vec') else 'cap' if ty.endswith(('ring','arena')) else 'tag' if ty.endswith('box') else 'next' if ty.endswith(('node','dn','rec')) else 'left'}), memory(*z)) by {{ close(); }}\n    fold({r});\n"+X)
        J['openother']=("    *q = 1;\n    *q = 2;\n",own+nn,f"    unfold({r});\n"+st1+h("separate(memory(*q), memory(n->%s))"%('data' if ty.endswith('vec') else 'cap' if ty.endswith(('ring','arena')) else 'tag' if ty.endswith('box') else 'next' if ty.endswith(('node','dn','rec')) else 'left'))+f"    fold({r});\n"+h(q)+X)
    if n not in LISTS|MATCH:
        J['withtwice']=("    *q = 1;\n    *q = 2;\n    *q = 3;\n",rz,f"    with ({r}) {{\n        step();\n    }}\n"+h(f"separate(memory(*q), {E})")+f"    with ({r}) {{\n        step();\n    }}\n"+h(f"separate(memory(*q), {E})")+h(f"separate({E}, memory(*z))")+X)
        J['withread']=("    *q = 1;\n    *q = 2;\n",rz,f"    with ({r}) {{\n"+h(f"separate({E}, memory(*z))",'        ')+f"    }}\n"+h(z)+st1+h(z)+X)
        J['withpt']=("    *q = 1;\n    *q = 2;\n",own,f"    step();\n    let mid = statement(1).entry;\n    with ({r}) {{\n        step();\n    }}\n"+h(f"separate(memory(*q), at(mid, {r}))")+X)
    J['point']=("    *q = 1;\n    *q = 2;\n    *q = 3;\n",own,st1+"    let mid = statement(1).entry;\n"+st1+h(f"separate(memory(*q), at(mid, {r}))")+st1+h(f"separate(memory(*q), at(mid, {r}))")+h(f"separate(memory(*q), at(statement(2).entry, {r}))")+X)
    J['early']=("    if (k) {\n        *q = 1;\n        return;\n    }\n    *q = 2;\n    *q = 3;\n",rz+f"    ensures {z};\n    ensures {q};\n","    if k != 0 {\n        step_until(function.exit);\n        close();\n    } else {\n        step_until(function.exit);\n        close();\n    }\n")
    J['joined']=("    if (k) {\n        *q = 1;\n    } else {\n        *q = 2;\n    }\n    *q = 3;\n",rz+f"    ensures {z};\n",f"    branch ensuring {{ owns *q; }} {{\n        true => {{ step(); }}\n        false => {{ step(); }}\n    }}\n"+h(z)+st1+h(z)+X)
    J['taken']=("    int t = 0;\n    touch(&t);\n    *q = t;\n",rz+f"    ensures {z};\n",st1+st1+h(f"separate({r}, memory(t))")+h(z)+X)
    J['loopafter']=("    int i = 0;\n    while (i < 3) {\n        touch(q);\n        i = i + 1;\n    }\n    *q = 4;\n",rz+f"    ensures {z};\n    ensures {q};\n",f"    step_until(loop(0).entry);\n    loop {{\n        invariant 0 <= i;\n        invariant i <= 3;\n        decreases 3 - i;\n        owns *q;\n    }}\n"+h(z)+h(f"separate(memory(*q), {E})")+st1+h(z)+X)
    J['range']=("    q[0] = 1;\n    q[1] = 2;\n",f"    owns {o};\n    owns q[0..4];\n    ensures separate({r}, memory(q[0..4]));\n",h(f"separate({r}, memory(q[0..4]))")+st1+h(f"separate({r}, memory(q[1..3]))")+st1+h(f"separate(memory(q[0..4]), {E})")+X)
    for k,(cb,ct,pr) in J.items():
        a,b=F(ty,cb,ct,pr); t='touch(' in cb
        wr(f'{n}__{k}',st,decl,(H if t else '')+a,(HK if t else '')+b)
    # two structures
    bi=call.format(p='p'); bo=('m: ' if inst else '')+bi
    bc=f"void bump({ty} *p) {{ }}\n"; bk=f"void bump({ty}* p) {{ owns {bo}; }} by {{ step_until(function.exit); close(); }}\n"
    tw=f"separate({r}, {r2})"; te=f"separate({E}, {E2})"; cp=f'{ty} *m, int *q'; kp=f'{ty}* m, int32* q'
    o12=f"    owns {o};\n    owns {o2};\n    owns *q;\n"
    T={'twocall':("    bump(n);\n    *q = 1;\n    bump(m);\n",o12,st1+h(tw)+st1+h(te)+st1+h(tw)+h(te)+X),
       'twoexit':("    *q = 1;\n    bump(n);\n",o12+f"    ensures {te};\n    ensures {tw};\n",X)}
    if n not in LISTS|MATCH: T['twowith']=("    *q = 1;\n    *q = 2;\n",o12,f"    with ({r}) {{\n        step();\n{h(f'separate({E}, {r2})','        ')}    }}\n"+h(te)+h(tw)+st1+h(te)+X)
    if n not in LISTS|MATCH and n!='box_mix': T['twoopen']=("    *q = 1;\n    *q = 2;\n",o12,f"    unfold({r});\n    step();\n"+h(f"separate(memory(n->{ 'data' if ty.endswith('vec') else 'cap' if ty.endswith(('ring','arena')) else 'tag' if ty.endswith('box') else 'next'}), {r2})")+f"    fold({r});\n"+h(tw)+h(te)+X)
    if inst:
        b1="    step(bump, { m: l });\n"; b2="    step(bump, { m: l2 });\n"
        T['twocall']=(T['twocall'][0],o12,b1+h(tw)+st1+h(te)+b2+h(tw)+h(te)+X)
        T['twoexit']=(T['twoexit'][0],T['twoexit'][1],st1+b1+X)
    for k,(cb,ct,pr) in T.items():
        a,b=F(ty,cb,ct,pr,cp,kp); t='bump(' in cb
        wr(f'{n}__{k}',st,decl,(bc if t else '')+a,(bk if t else '')+b)
    if n in CHILD:
        op=f"    let {{ inner: v }} = unfold({r});\n"; fo=(f"    fold({r});\n" if inst else f"    fold({c}, {{ inner: v }});\n")
        for k,b in {'child':h("separate(v, memory(*q))")+st1+h("separate(v, memory(*q))")+h("separate(v, memory(*n))"),
                    'childname':"    let opened = statement(0).entry;\n"+st1+h(f"separate(memory(*q), {E})")}.items():
            a,kk=F(ty,"    *q = 1;\n    *q = 2;\n",own,op+b+fo+X); wr(f'{n}__{k}',st,decl,a,kk)
