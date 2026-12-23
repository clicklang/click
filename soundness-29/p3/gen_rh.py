exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7702h'
AU='authorized resource tok(o: int32*) {}\nresource ctl(o: int32*) { owns *o; owns authority(tok(o)); fact *o == count(tok(o)); }\nabstract resource tk(o: int32*);\nresource h(o: int32*) { owns tok(o); }\nresource hb(o: int32*) { owns allocation(o, 4); }\n'
def r(n,k,con,fn): cfd(O,'%s_%s'%(k,n),'void cb(int *o);\n',AU+'contract void K(int32* o) { %s }\nextern void cb(int32* o) { %s }\ntheorem th() { ensures K(&cb) by { reveal(K(&cb)); close(); } }\n'%(con,fn))
for nm,x,k in (('tok','tok(o)','F'),('tk','tk(o)','T'),('h','h(o)','F'),('hb','hb(o)','F'),('blk','allocation(o, 4)','F'),('mem','o[0..1]','T')):
    r('in_'+nm,k,'consumes %s;'%x,'ensures 1 == 1;'); r('ctlin_'+nm,k,'owns ctl(o); consumes %s;'%x,'owns ctl(o);'); r('two_'+nm,k,'consumes 2 of %s;'%x,'consumes %s;'%x) if nm=='tok' else None; r('gd_'+nm,k,'consumes %s;'%x,'requires 1 == 1; if o == 0 { consumes %s; }'%x)
