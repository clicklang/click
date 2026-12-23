import re
p='gen_83cy_.py'; s=open(p).read()
s=s.replace("def w(n,k,cpp,click,fn='f',tail='pass',hdr=''):","def w(n,k,cpp,click,fn='f',tail='pass',hdr=''):\n    R='\\n'.join(l for l in globals()['R'].split('\\n') if not ('slot(z: Z' in l and not re.search(r'(?<!C)Z\\b',cpp)) and not ('CZ' in l and 'CZ' not in cpp))",1)
open(p,'w').write('import re\n'+s)
