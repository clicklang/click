import subprocess,time,os
S=os.environ['S']
def prog(n,kind,call):
    cs=', '.join(f'int *p{i}' for i in range(n)); ks=', '.join(f'int32* p{i}' for i in range(n))
    if kind=='ptr': r=' '.join(f'requires p{i} == p{i+1};' for i in range(n-1))+f' requires p{n-1} == &s;'
    else: r=' '.join(f'requires address(p{i}) == address(p{i+1});' for i in range(n-1))+f' requires address(p{n-1}) == address(&s);'
    b='g(p0); ' if call else ''
    c=f'int s;\nint t;\nvoid g(int *p);\nint top({cs}) {{ {b}return t; }}\n'
    k=f'verifying "t.c";\nextern void g(int32* p) {{ consumes *p; }}\nint32 top({ks}) {{ {r} consumes *p0; }}\n'
    return f'# x\n```c filename=t.c\n{c}```\n```click\n{k}```\n```expect\npass\n```\n'
for kind in ('ptr','num'):
    for n in (25,50,100,200):
        o=[]
        for b in ('t21','u21'):
            for call in (0,1):
                open('t.md','w').write(prog(n,kind,call)); a=[]
                for _ in range(2):
                    t=time.time(); p=subprocess.run([f'{S}/bin/click-{b}','verify','t.md'],capture_output=True,text=True,timeout=250); a.append(time.time()-t)
                o.append(f'{b}/{"call" if call else "none"} {p.returncode} {min(a):.2f}')
        print(kind,n,' | '.join(o),flush=True)
