import re,os
t=open('u.md').read(); os.makedirs('7668b/F_own',exist_ok=True)
b=re.findall(r'```(\S+)(?: filename=(\S+))?\n(.*?)```',t,re.S); open('7668b/F_own/'+b[0][1],'w').write(b[0][2]); open('7668b/F_own/p.click','w').write(b[1][2])
