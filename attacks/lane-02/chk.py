import re,sys,random,importlib
mod,rep,dirn=sys.argv[1:4]; g=importlib.import_module(mod)
n=0;odd=[]
for l in open(rep):
    m=re.match(r'(FALSE|GAP) (\d+)',l)
    if not m: continue
    n+=1; s=int(m[2]); c,k,w,why,tag=g.gen(random.Random(s)); r=re.findall(r'm = ([^0;][^;]*);',c)
    v=r[-1] if r else '?'; hid='&file::'+v in re.findall(r'fold\(cell\((\S+?)\)\); fold\(hid',k)
    if v not in('s','t') or (len(sys.argv)>4 and not hid): odd.append((s,v,why))
print(rep,'accepted false',n,'not explained:',odd)
