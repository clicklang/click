import re,w,subprocess,os,sys
S=os.environ['S']; rows={}
for n,c,k,m in w.C:
    fam,b=n.split('_',1)
    if fam not in('f','k','o','y','n','s','m','i','q') or b not in('w1','w2','w3','w4','w5'): continue
    r=[]
    for tag,kk in (('views',k),('owns',k.replace('views b->p; ','owns b->p; '))):
        f='nm/ow_%s_%s.md'%(tag,n); open(f,'w').write('# x\n```c filename=t.c\n%s```\n```click\nverifying "t.c";\n%s```\n```expect\npass\n```\n'%(c,kk))
        for bb in ('370b','370v'):
            p=subprocess.run([S+'/bin/click-'+bb,'verify',f],capture_output=True,text=True); z=p.stdout+p.stderr
            r.append('ACC' if p.returncode==0 else 'freed' if 'freed' in z else 'other')
    rows.setdefault(fam,[]).append((b,r))
for fam,l in rows.items():
    print(fam,'| views 370b/370v:',' '.join(b+':'+r[0]+'/'+r[1] for b,r in l),'| owns:',' '.join(b+':'+r[2]+'/'+r[3] for b,r in l))
