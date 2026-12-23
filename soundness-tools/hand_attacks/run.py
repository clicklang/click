import subprocess,sys,re
# name | C | click prelude+contract with {} for claim body | proof | (label, expected, ensures)
def T(name,c,k,claims):
    for lab,ens in claims:
        f=f'{name}.{lab}.md'; open(f,'w').write(f'# t\n```c filename=g.c\n{c}\n```\n```click\nverifying "g.c";\n{k.replace("@",ens)}\n```\n')
        q=subprocess.run([sys.argv[1],'verify',f],capture_output=True,text=True,timeout=120); m=[x for x in (q.stdout+q.stderr).split('\n') if x.strip()]
        flag='  <<<<<' if (lab[0]=='F')==(q.returncode==0) else ''
        print(f'{name:10}{lab:4}{q.returncode}{flag} {" | ".join(m[1:4])[:230] if q.returncode else ""}')
exec(open(sys.argv[2]).read())
