cut -f2 $1 | sort | uniq -c
echo "-- interesting"; grep -P '\t(T-\S+ F-(ok|INT|TIME)|T-(INT|TIME)|UB-(ok|INT|TIME)|CC)' $1 | cut -c1-900 | head -${2:-8}
echo "-- why not"; grep -P '\tT-REF' $1 | cut -f4 | grep -oE '(syntax error|tactic error|unsuccessful search|type error|incomplete proof|error)[^|]*\|[^|]*\|[^|]*(\|[^|]*)?' | sed -E 's/`?[0-9]+[tfnu]\.md[:0-9]*//g; s/[0-9]+/N/g' | cut -c1-170 | sort | uniq -c | sort -rn | head -14
