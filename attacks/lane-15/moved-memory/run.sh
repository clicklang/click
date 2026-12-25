# run.sh BIN DIR OUT
export B=$1 D=$2; cut -f1 $D/index.tsv | xargs -P${J:-3} -I{} sh -c 'o=$(timeout 60 $B verify $D/{}.md 2>&1); e=$?; m=$(printf "%s" "$o" | grep -vE "^ *$|selected" | head -3 | tr "\n\t" "  " | cut -c1-230); printf "%s\t%s\t%s\n" "{}" "$e" "$m"' | sort > $3
join -t"$(printf '\t')" <(sort $D/index.tsv) $3 | awk -F'\t' '{k=($2?"true":"false") ($3==0?" verifies":($3==1?" refused":" exit" $3)); c[k]++} END{for(k in c)print k,c[k]}'
