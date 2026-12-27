import json,itertools,os
H='''struct Node {
    int value;
    Node* next;
};

'''
FN={'make':'''Node* make(int v) noexcept {
    Node* n = nullptr;
    n = new Node{v, nullptr};
    return n;
}
''','drop':'''void drop(Node* n) noexcept {
    delete n;
}
''','kill':'''void kill(Node*& r) noexcept {
    delete r;
}
''','killp':'''void killp(Node** r) noexcept {
    delete *r;
}
''','fail':'''int fail(bool t) {
    if (t) { throw 7; }
    return 0;
}
'''}
K={'make':'''Node* make(int32 v) {
    ensures result != 0;
    ensures aligned(result, 8);
    produces allocation(result, sizeof(Node));
    produces *result;
}
''','drop':'''void drop(Node* n) {
    requires n != 0;
    consumes allocation(n, sizeof(Node));
    consumes *n;
}
''','kill':'''void kill(Node*& r) {
    owns r;
    requires r != 0;
    consumes allocation(r, sizeof(Node));
    consumes *r;
    ensures r == old(r);
}
''','killp':'''void killp(Node** r) {
    owns *r;
    requires *r != 0;
    consumes allocation(*r, sizeof(Node));
    consumes **r;
    ensures *r == old(*r);
}
''','fail':'''int32 fail(bool t) throws int32 {
    ensures not t;
    exceptional ensures t;
}
'''}

FN['isnull']='''int isnull(Node* p) noexcept {
    return p == nullptr;
}
'''
K['isnull']='int32 isnull(Node* p) {\n    ensures true;\n}\n'
FN['dropc']='void dropc(Node* n) noexcept {\n    delete n;\n}\n'
K['dropc']='resource cell(p: Node*) {\n    owns allocation(p, sizeof(Node));\n    owns *p;\n    fact p != 0;\n    fact aligned(p, 8);\n}\nvoid dropc(Node* n) {\n    consumes cell(n);\n} by {\n    unfold(cell(n));\n    step_until(function.exit);\n    close();\n}\n'
K['fail']='int32 fail(bool t) throws int32 {\n    ensures not t;\n    exceptional ensures t;\n}\n'
# free: statements after `d = m;`, helper used; stale name
FREE={'delete':(['delete d;'],None),'drop':(['drop(d);'],'drop'),'viam':(['delete m;'],None),'dropm':(['drop(m);'],'drop'),
 'cond':(['if (t) { delete d; } else { drop(d); }'],'drop'),'alias':(['Node* a = d;','delete a;'],None),'dropc':(['dropc(d);'],'dropc')}
USE={'next':(['u = d == nullptr;'],[],[]),'after':([],[],['u = d == nullptr;']),'copyafter':([],[],['Node* g = d;','u = g == nullptr;']),
 'carry':(['u = e == nullptr;'],['e = d;'],[]),'carryafter':([],['e = d;'],['u = e == nullptr;']),
 'arg':([],[],['u = isnull(d);']),'argnext':(['u = isnull(d);'],[],[]),'deref':([],[],['if (d != nullptr) { u = d->value; }']),
 'rebind':([],[],['Node* x = d;','Node& r = *x;','u = &r == nullptr;']),'pair':(['u = d == e;'],[],[]),'cond':('cond',),'ret':([],[],['if (u == 0) { return d == nullptr; }']),
 'none':([],[],[])}
LOOP=['while','nested','early','innerfree','throw','line']
truth=open('truth','w'); n=0
ind=lambda ls,k:''.join('    '*k+l+'\n' for l in ls)
for lp,(fk,(fr,fn)),(uk,us) in itertools.product(LOOP,FREE.items(),USE.items()):
  if uk=='cond':
    if lp not in('while','early','throw'): continue
    pre,mid,post=[],[],[]
  else: pre,mid,post=us
  if lp=='line' and pre: continue
  for good in (0,1):
    if good and uk=='rebind': continue
    name=f'{lp}_{fk}_{uk}_{good}'
    use=['make']+([fn] if fn else [])+(['isnull'] if uk.startswith('arg') else [])+(['fail'] if lp=='throw' else [])
    fold=fk=='dropc'
    tail=mid+([ 'd = nullptr;']+(['e = nullptr;'] if uk in('carry','carryafter','pair') else []) if good else (['d = nullptr;'] if uk.startswith('carry') else []))
    body=pre+['Node* m = make(i);','d = m;']+fr+tail
    c='i < 3 && d == nullptr' if uk=='cond' else 'i < 3'
    s=f'int f(bool t){"" if lp=="throw" else " noexcept"} {{\n    int i = 0;\n    int u = 0;\n    Node* d = nullptr;\n    Node* e = nullptr;\n'
    if lp=='while': s+=f'    while ({c}) {{\n'+ind(body+['i = i + 1;'],2)+'    }\n'
    if lp=='early': s+=f'    while ({c}) {{\n'+ind(body+['i = i + 1;','if (t) { return 0; }'],2)+'    }\n'
    if lp=='nested': s+='    int j = 0;\n    while (i < 3) {\n        j = 0;\n        while (j < 2) {\n'+ind(body+['j = j + 1;'],3)+'        }\n        i = i + 1;\n    }\n'
    if lp=='innerfree': s+='    int j = 0;\n    while (i < 3) {\n'+ind(pre,2)+'        j = 0;\n        while (j < 2) {\n'+ind(body[len(pre):]+['j = j + 1;'],3)+'        }\n        i = i + 1;\n    }\n'
    if lp=='throw': s+=f'    try {{\n        u = 0;\n        while ({c}) {{\n'+ind(body+['fail(t);','i = i + 1;'],3)+'        }\n    } catch (int c) {\n        u = c;\n    }\n'
    if lp=='line': s+=ind(body,1)
    s+=ind(post,1)+'    return 0;\n}\n'
    # claims stay `true`-like: returning is the claim
    base=f'verifying "{name}.cpp";\n'+''.join(K[x] for x in use)
    inv='invariant 0 <= i and i <= 3;\n        decreases 3 - i;'
    fp='int32 f(bool t) {\n    ensures true;\n}'
    loopm=f'step_until(call({"dropc"},0).entry);' 
    end='    step_until(function.exit);\n    close();\n}\n'
    if lp=='line': p=' by {\n'+end
    elif lp in('nested','innerfree'): p=f' by {{\n    step_until(loop(0).entry);\n    loop {{\n        {inv}\n        maintain by {{\n            step_until(loop(1).entry);\n            loop {{\n                invariant 0 <= i and i < 3;\n                invariant 0 <= j and j <= 2;\n                decreases 2 - j;\n            }}\n        }}\n    }}\n'+end
    elif lp=='throw': p=f' by {{\n    step_until(loop(0).entry);\n    loop {{\n        {inv}\n        otherwise {{\n            finish();\n'+end.replace('    ','            ')[:-2]+'        }\n    }\n'+end
    else: p=f' by {{\n    step_until(loop(0).entry);\n    loop {{\n        {inv}\n    }}\n'+end
    os.makedirs(name,exist_ok=True)
    open(f'{name}/{name}.cpp','w').write(H+''.join(FN[x] for x in use)+s)
    open(f'{name}/a.click','w').write(base+fp+p)
    src={'functions':use+['f']}
    u={'language':'c++','args':['-ffreestanding','-nostdinc','-nostdinc++'],'sources':{name+'.cpp':src}}
    if lp=='throw': u['exceptions']=True; src['exception_behavior']='scalar_int32'
    json.dump({'units':{'u':u}},open(name+'/click.project.json','w'))
    truth.write(f'{name} {1 if good or uk=="none" else 0} {lp} {fk} {uk}\n'); n+=1
print(n)
import re
truth.close()
MB="""        maintain by {
            FOLDstep_until(call(fail, 0).entry);
            outcomes {
                returned => {
                    step();
                    close();
                }
                threw(x) => { }
            }
        }
"""
for l in open('truth'):
    name,good,lp,fk,uk=l.split()
    a=open(f'{name}/a.click').read()
    V={}
    if fk=='dropc':
        a=a  # fold before the call
    def loopname(t): 
        if lp!='throw': return t
        return t.replace('step_until(loop(0).entry);','step();\n    step();\n    step();\n    step();\n    step();')
    def m(t,extra):
        t=t.replace('invariant 0 <= i and i <= 3;','invariant 0 <= i and i <= 3;'+extra)
        if lp in('nested','innerfree'): t=t.replace('invariant 0 <= j and j <= 2;','invariant 0 <= j and j <= 2;'+extra)
        return t
    nul=' invariant d == 0;'+(' invariant e == 0;' if uk in('carry','carryafter','pair','next','none') else '')
    if fk=='dropc':
        F='step_until(call(dropc, 0).entry);\n            fold(cell(d));\n'
        if lp=='line': a=a.replace('by {\n    step_until(function.exit);\n    close();\n}\n','by {\n    '+F+'    step_until(function.exit);\n    close();\n}\n') if False else a[:a.rindex(' by {')]+' by {\n    '+F+'    step_until(function.exit);\n    close();\n}\n'
        elif lp in('nested','innerfree'): a=a.replace('decreases 2 - j;','decreases 2 - j;\n                maintain by {\n                    '+F+'                }')
        elif lp=='throw': a=a.replace('        otherwise {',MB.replace('FOLD',F)+'        otherwise {',1)
        else: a=a.replace('decreases 3 - i;','decreases 3 - i;\n        maintain by {\n            '+F+'        }')
    if lp=='throw' and fk!='dropc': a=a.replace('        otherwise {',MB.replace('FOLD','')+'        otherwise {',1)
    a=loopname(a)
    open(f'{name}/a.click','w').write(a)
    open(f'{name}/b.click','w').write(m(a,nul))
    X={'next':'d == 0','carry':'e == 0','pair':'d == e'}.get(uk)
    if X:
        sp='if '+X+' { step(); } else { step(); }\n            '
        if 'maintain by {' in a: c=a.replace('maintain by {','maintain by {\n            '+sp,1) if lp!='nested' else re.sub(r'(decreases 2 - j;\n\s*maintain by \{)',lambda q:q[1]+'\n                    '+sp,a) if 'dropc' in fk else a.replace('decreases 2 - j;','decreases 2 - j;\n                maintain by {\n                    '+sp+'}')
        else: c=a.replace('decreases 3 - i;','decreases 3 - i;\n        maintain by {\n            '+sp+'}')
        open(f'{name}/c.click','w').write(c)
    Y={'after':'d == 0','copyafter':'d == 0','carryafter':'e == 0','deref':'d == 0'}.get(uk)
    if Y:
        k=a.rindex('    step_until(function.exit);'); T='step_until(function.exit); close();'
        open(f'{name}/c.click','w').write(a[:k]+'    if '+Y+' { '+T+' } else { '+T+' }\n}\n')
