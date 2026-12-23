cmpd () 
{ 
    for d in $2;
    do
        bash par3.sh $1 $d master4;
        python3 - $d <<'E'
import re,sys
d=sys.argv[1]; g=[];l=[];f=[];n=0;k=[]
for x in open('/tmp/claude-0/s/559362094638/scratchpad/p3/%s/out'%d):
    m=re.match(r'([TF]_\S+) base=(\d+) pr=(\d+)(.*)',x)
    if not m: continue
    t,b,p,r=m.groups(); n+=1
    if t[0]=='F' and p=='0': (f if b!='0' else k).append(t)
    if t[0]=='T' and b=='0'!=p: l.append(t+r[:150])
    if t[0]=='T' and p=='0'!=b: g.append(t)
print(d,n,'NEWFALSE',f,'bothfalse',k,'LOST',l,'gain',len(g),g[:12])
E

    done
}
