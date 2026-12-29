import re,subprocess,sys,os,collections
from concurrent.futures import ThreadPoolExecutor as X
"""Harness. Usage of every program set: python3 SET.py CLICK[,CLICK...] [name regex] [message width].
CLICK is the path of a click binary. Programs are written to ./p."""
P=[]
def add(n,t,c,k): P.append((n,t,c,k))
def main():
    def run(p):
        n,t,c,k=p; f='p/'+n+'.md'; os.makedirs('p',exist_ok=True); r=[]
        open(f,'w').write(f'# x\n\n```c filename=a.c\n{c}\n```\n\n```click\nverifying "a.c";\n{k}\n```\n\n```expect\npass\n```\n')
        for b in sys.argv[1].split(','):
            try: q=subprocess.run([b,'verify',f],capture_output=True,text=True,timeout=120)
            except subprocess.TimeoutExpired: r.append('TIME'); continue
            r.append('OK' if q.returncode==0 else re.sub(r'\S*\.md\S*|tactic \d+|@\S+|path \d','',' '.join((q.stderr+q.stdout).split()))[:W])
        return n,t,r
    W=int(sys.argv[3]) if len(sys.argv)>3 else 200
    d=collections.OrderedDict(); Q=[p for p in P if re.search(sys.argv[2] if len(sys.argv)>2 else '',p[0])]
    assert len({p[0] for p in Q})==len(Q)
    with X(3) as x:
        for n,t,r in x.map(run,Q): d.setdefault((t,*r),[]).append(n)
    bad=[]
    for k,v in d.items():
        m='<<<<ACCEPTED ' if not k[0] and k[-1]=='OK' else '<<lost ' if k[0] and k[-1]!='OK' and k[1]=='OK' else ''
        print(m+('TRUE ' if k[0] else 'false'),' | '.join(k[1:]),'\n    ',*v)
    print(len(Q),'programs',sum(1 for p in Q if not p[1]),'false')
