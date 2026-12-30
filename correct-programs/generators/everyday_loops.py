# correct everyday loops: owner kind x struct x writes before x call shape x loop shape
import itertools,sys
S='lp/'  # output directory; create it first
ST={'mix':'struct o { int *p; int k; };','int3':'struct o { int x; int k; int z; };','ch':'struct o { char c; int k; };'}
DEF={'raw':('*{0}','',[],[]),
'fold':('held({0})','resource held(o: struct o*) { owns *o; }\n',['held'],0),
'nest':('held({0})','resource in0(o: struct o*) { owns *o; }\nresource held(o: struct o*) { owns in0(o); }\n',['in0','held'],0),
'mem':('held({0})','resource held(o: struct o*) { owns o->k; }\n',['held'],0),
'cond':('held({0})','resource held(o: struct o*) { if o != 0 { owns *o; } }\n',['held'],0),
'fact':('held({0})','resource held(o: struct o*) { owns *o; fact o->k >= 0; }\n',['held'],0)}
n=0
for (s,sd),(d,(cl,rd,names,_)),pre,shape,lp in itertools.product(ST.items(),DEF.items(),(0,1),('owns','cons','views','pg','two','turn'),('while','break','nested','after')):
    if d=='fact' and not pre: ini='requires a->k >= 0; '
    else: ini=''
    if d=='mem': own='owns a->k;'
    else: own='owns *a;'
    if d=='raw' and shape=='cons': continue   # one clause says it
    A=cl.format
    pro,ext,body,st={'owns':('void poke(struct o *o);',f'extern void poke(struct o* o) {{ owns {A("o")}; }}\n','poke(a);','step(); '),
    'cons':('void poke(struct o *o);',f'extern void poke(struct o* o) {{ owns {A("o")}; }}\n','poke(a); poke(a);','step(); step(); '),
    'views':('int peek(struct o *o);',f'extern int32 peek(struct o* o) {{ views {A("o")}; }}\n','peek(a);','step(); '),
    'pg':('void put(struct o *o); void get(struct o *o);',f'extern void put(struct o* o) {{ consumes {A("o")}; }}\nextern void get(struct o* o) {{ produces {A("o")}; }}\n','put(a); get(a);','step(); step(); '),
    'two':('void poke(struct o *o); int peek(struct o *o);',f'extern void poke(struct o* o) {{ owns {A("o")}; }}\nextern int32 peek(struct o* o) {{ views {A("o")}; }}\n','peek(a); poke(a);','step(); step(); '),
    'turn':('struct o *turn(struct o *o);',f'extern struct o* turn(struct o* o) {{ consumes {A("o")}; produces {A("result")}; ensures result == o; }}\n','turn(a);','step(); ')}[shape]
    if d=='cond': ini+='requires a != 0; '
    fo=''.join(f'fold({x}(a)); ' for x in names); un=''.join(f'unfold({x}(a)); ' for x in reversed(names))
    w='a->k = 1; ' if pre else ''; ws='step(); ' if pre else ''
    inv=f'owns {A("a")};'
    one=f'loop {{ decreases k - i; {inv} maintain by {{ {st}step(); close(); }} }} '
    if lp=='while': c=f'int i = 0; while (i < k) {{ {body} i = i + 1; }} return 0;'; pf=f'step_until(loop(0).entry); {one}{un}'
    elif lp=='after': c=f'int i = 0; while (i < k) {{ {body} i = i + 1; }} int s = a->k; return s == s;'; pf=f'step_until(loop(0).entry); {one}{un}'
    elif lp=='break': c=f'int i = 0; while (1) {{ if (i >= k) {{ break; }} {body} i = i + 1; }} return 0;'; pf=f'step_until(loop(0).entry); loop {{ decreases k - i; {inv} maintain by {{ branch {{ true => {{ finish(); close(); }} false => {{ finish(); {st}step(); close(); }} }} }} }} {un}'
    else: c=f'int i = 0; while (i < k) {{ int j = 0; while (j < k) {{ {body} j = j + 1; }} {body} i = i + 1; }} return 0;'; pf=f'step_until(loop(0).entry); loop {{ decreases k - i; {inv} maintain by {{ step(); step(); loop {{ decreases k - j; {inv} maintain by {{ {st}step(); close(); }} }} {st}step(); close(); }} }} {un}'
    res='result == 1' if lp=='after' else 'result == 0'
    t=f'# x\n\n```c filename=a.c\n{sd}\n{pro}\nint f(struct o *a, int k) {{ {w}{c} }}\n```\n\n```click\nverifying "a.c";\n{rd}{ext}int32 f(struct o* a, int32 k) {{ {ini}{own} ensures {res}; }} by {{ {ws}{fo}{pf}step_until(function.exit); close(); }}\n```\n\n```expect\npass\n```\n'
    open(S+f'{s}_{d}_{pre}_{shape}_{lp}.md','w').write(t); n+=1
print(n)
