import sys; from gen import *; from h import *
lo,hi=map(int,sys.argv.pop(1).split('-')); fs=list(Fs.values())
for i in range(lo,hi):
    f=fs[i%len(fs)]; R=random.Random(i*7919); cs='fcb'[(i//len(fs))%3]
    g=gen(i,f,cs,R.randint(2,5),R.random()<.4,R.random()<.4)
    if g: add(f'{f.name}_{cs}_{i}',1,*g)
main()
