import h,hh,sys
o=h.progs
def progs(pre,P,vs):
    return {k:s.replace('d()','d(p: int32*, q: int32*)').replace('theorem v(','theorem v(p: int32*, q: int32*, ').replace('apply(v(','apply(v(p, q, ') for k,s in o(pre,P,vs).items()}
import a6; hh.main(a6.C,progs=progs)
