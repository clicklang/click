import subprocess,sys,os,re,concurrent.futures as c
B,d,out=sys.argv[1:4]
fs=sorted(f for f in os.listdir(d) if f.endswith('.click'))
def run(f):
    try: q=subprocess.run([B,'verify',f],cwd=d,capture_output=True,text=True,timeout=120); r='pass' if q.returncode==0 else 'fail'; t=q.stdout+q.stderr
    except subprocess.TimeoutExpired: r='time';t=''
    return f[:-6],r,re.sub(r'\s+',' ',t)[:400]
with c.ThreadPoolExecutor(int(sys.argv[4]) if len(sys.argv)>4 else 3) as p, open(out,'w') as o:
    for x in p.map(run,fs): o.write('\t'.join(x)+'\n')
