import subprocess,sys,os
from concurrent.futures import ThreadPoolExecutor
S=os.environ['S']; bs=sys.argv[1].split(',')
def one(f):
    r=[]
    for b in bs:
        try: p=subprocess.run([f'{S}/bin/click-{b}','verify',f],capture_output=True,text=True,timeout=600,cwd=S+'/w370v'); r.append((p.returncode,p.stdout+p.stderr))
        except subprocess.TimeoutExpired: r.append(('time',''))
    return f,r
fs=open(sys.argv[2]).read().split(); n=d=0
with ThreadPoolExecutor(4) as ex:
    for f,r in ex.map(one,fs):
        n+=1
        if r[0]!=r[1]: d+=1; print(f,r[0][0],r[1][0],'VERDICT' if r[0][0]!=r[1][0] else 'text',flush=True); open(S+'/p27/diff.txt','a').write(f'=== {f}\n--- old\n{r[0][1]}\n--- new\n{r[1][1]}\n')
print('done',n,'differ',d)
