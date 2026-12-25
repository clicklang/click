import pat,sys,re,subprocess,os
S=os.environ['S']; rx=re.compile(sys.argv[2] if len(sys.argv)>2 else ''); bs=sys.argv[1].split(',')
for n,c,k,m in pat.C:
    if not rx.search(n): continue
    f=f'n/v_{n}.md'; open(f,'w').write(f'# x\n```c filename=t.c\n{c}```\n```click\nverifying "t.c";\n{k}```\n```expect\npass\n```\n'); v=[]
    for b in bs:
        p=subprocess.run([f'{S}/bin/click-{b}','verify',f],capture_output=True,text=True); z=re.sub(r'\s*\n\s*',' | ',p.stdout+p.stderr); v.append('ok' if p.returncode==0 else 'freed' if 'into a freed' in z or 'realloc' in z and 'indeterminate' in z else 'REF')
    x=v[-1]; print(n,*v,'<<< '+z[:330] if (n[0]=='U')!=(x=='freed') else '',flush=True)
