import json,collections,re,sys
S='/tmp/claude-0/s/003316636850/scratchpad/v/lp/all-'; L=lambda b:json.load(open(S+b+'.json'))
a,l,n=L('rel-m22'),L('rel-l7c'),L(sys.argv[1])
def good(f): b=f.split('/')[-1]; return 'FALSE' not in b and '/false' not in f and not re.search(r'(^|-)F\d*_|^F',b.split('--')[-1])
def m(x): return ' '.join(y.strip() for y in x[1].split('\n') if y.strip() and not re.search(r'click:\d|assumptions|baseline|error:$',y))[:130]
for nm,o in(('l7c',l),('master',a)):
    d=[f for f in n if o[f][0] and not n[f][0]]; g=[f for f in d if good(f)]
    print('==',nm,'lost',len(d),'not labelled false',len(g)); c=collections.defaultdict(list)
    for f in g: c[re.sub(r'\w+\.click\S*','',m(n[f]))[:100]].append(f)
    for k,v in sorted(c.items(),key=lambda x:-len(x[1]))[:14]: print(len(v),k,v[:3], 'both-lost' if nm=='master' and all(not l[f][0] for f in v) else '')
