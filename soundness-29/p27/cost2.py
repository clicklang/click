import re,subprocess,os
exec(open('cost.py').read().split('for nv,nf,st')[0])
for nv,nf,st in ((1,1,0),(4,1,0),(8,1,0),(16,1,0),(4,4,0),(8,8,0),(4,4,4)):
    t=prog(nv,nf,st)
    t=t.replace('owns g[0..1];',''.join(f'requires b{i}->p == p{i%nf}; ' for i in range(nv))+'owns g[0..1];')
    open('n/cost.md','w').write(t); o=[]
    for b in ('rel363','370v'):
        p=subprocess.run([S+'/bin/click-'+b,'profile','n/cost.md','--threshold','1ms','--top','40'],capture_output=True,text=True); z=p.stdout+p.stderr
        o.append((p.returncode,sum(int(u) for u in re.findall(r'(\d+) units\s+n/cost.md',z)),z if p.returncode else ''))
    print(nv,nf,st,[x[:2] for x in o],o[0][2][:200])
