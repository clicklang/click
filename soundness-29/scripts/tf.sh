#!/bin/bash
# tf.sh <binary>: run every T*/F* dir here; print wrong ones
ls -d T* F* | xargs -P2 -I{} sh -c 'timeout 60 '$1' verify {}/p.click >{}/out 2>&1; echo {} $?' | sort > res; awk '{t=substr($1,1,1); if(t=="F"&&$2==0)print "ACCEPTS FALSE",$1; k=t" rc="$2; n[k]++} END{for(k in n)print k,n[k]}' res
