import sys; sys.path.insert(0,'.')
from h import *; from lib import *
for f in Fs.values():
  for cs in 'fcb':
    for n in NAMES:
      if n in('reset','take') and f.opt not in (1,2): continue
      if n in('drop','get') and cs!='f': continue
      c,k=callee(f,n,cs); add(f'{f.name}_{n}_{cs}',1,CS+c,f.res+'\n'+k)
main()
