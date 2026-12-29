import re,subprocess,os,glob,sys
from concurrent.futures import ThreadPoolExecutor as X
os.makedirs('cc',exist_ok=True)
fs=[f for f in glob.glob('p/*_[fcb]_1[0-9][0-9][0-9][0-9].md')]; fs=fs[::int(sys.argv[1])]
def go(f):
    t=open(f).read(); c=re.search(r'```c filename=a.c\n(.*?)\n```',t,re.S)[1]; k=t.split('```click')[1]
    objs=re.findall(r'struct o \*([ab])\b',re.search(r'int f\((.*?)\)',c)[1]); b=f'cc/{os.path.basename(f)[:-3]}'
    s='#include <stdio.h>\n'+c+'\nint main(void) { for (int c = 0; c < 2; c++) { int z = 0;\n'
    fk=k[k.rindex('int32 f('):]
    for o in objs: s+=f'struct o *{o} = calloc(1, sizeof *{o}); {o}->k = 1; {o}->p = calloc(1, 8);\n'
    s+='struct n *q = calloc(1, 8), *r = calloc(1, 8);\n'
    s+=f'f({", ".join(objs)}, q, r, &z, c);\n'
    for o in objs:
        if f'owns h{o}: held' in fk: s+=f'free({o}->p); '
        s+=f'free({o});\n'
    s+='} return 0; }\n'; open(b+'.c','w').write(s)
    r=subprocess.run(['gcc','-w','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all',b+'.c','-o',b],capture_output=True,text=True)
    if r.returncode: return f,'COMPILE '+r.stderr[:200]
    r=subprocess.run(['./'+b],capture_output=True,text=True,timeout=20); os.remove(b)
    return f,'' if r.returncode==0 else (re.findall(r'ERROR: .*|runtime error.*|SUMMARY.*',r.stderr) or ['?'])[0][:160]
with X(2) as x: R=list(x.map(go,fs))
bad=[r for r in R if r[1]]; print(len(R),'run',len(bad),'bad'); [print(*b) for b in bad[:12]]
