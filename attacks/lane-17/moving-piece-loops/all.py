import os,subprocess,sys,json
from concurrent.futures import ThreadPoolExecutor
S='/tmp/claude-0/s/003316636850/scratchpad'; A=f'{S}/wt8/attacks/lane-17'
fs=sorted(os.path.join(r,f) for r,_,g in os.walk(A) for f in g if f.endswith('.click'))
env=dict(os.environ,CLICK_CPP_EXPORTER=f'{S}/wt6/target/cpp-exporter/click-cpp-exporter',CLICK_CHARON='/home/user/click/target/charon/debug/charon')
def v(a):
    try: r=subprocess.run([f'{S}/bin/{a[0]}','verify',os.path.basename(a[1])],cwd=os.path.dirname(a[1]),capture_output=True,text=True,timeout=120,env=env); return r.returncode==0,(r.stdout+r.stderr)[:600]
    except subprocess.TimeoutExpired: return None,'timeout'
R={}
with ThreadPoolExecutor(4) as ex:
    for b in sys.argv[1:]:
        c=f'{S}/v/lp/all-{b}.json'
        if os.path.exists(c): R[b]=json.load(open(c)); continue
        R[b]={f[len(A)+1:]:x for f,x in zip(fs,ex.map(v,[(b,f) for f in fs]))}; json.dump(R[b],open(c,'w'))
B=sys.argv[1:]
for b in B: print(b,sum(x[0] is True for x in R[b].values()),'of',len(R[b]),'timeouts',sum(x[0] is None for x in R[b].values()))
for a in B[:-1]:
    for w,t in(('gained',True),('lost',False)):
        d=[f for f in R[a] if R[a][f][0]!=R[B[-1]][f][0] and (R[B[-1]][f][0] is True)==t]; print(B[-1],w,'vs',a,len(d)); print('   ',d[:70])
