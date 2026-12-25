# usage: borrowed.sh /path/to/click...  (absolute paths)
export RUST_MIN_STACK=8388608 # set CLICK_CHARON to a Charon binary
D=$(mktemp -d); cd $D
cat > a.rs <<'R'
pub fn t<T: Copy>(mut a: Option<T>, y: Option<T>) { let p = &mut a; *p = y; }
pub fn l<T: Copy>(w: Option<T>, y: Option<T>) { let mut a = w; let p = &mut a; *p = y; }
pub fn r<T: Copy>(w: Result<T, u8>, y: Result<T, u8>) { let mut a = w; let p = &mut a; *p = y; }
pub fn n<T: Copy>(w: Option<Option<T>>, y: Option<Option<T>>) { let mut a = w; let p = &mut a; *p = y; }
pub fn c(w: Option<u8>, y: Option<u8>) { let mut a = w; let p = &mut a; *p = y; }
pub fn ret<T>(mut x: Option<T>, y: Option<T>) -> Option<T> { let p = &mut x; *p = y; x }
pub fn both<T>(mut x: Option<T>, mut n: u64, y: Option<T>) -> u64 { let p = &mut x; let q = &mut n; *p = y; *q }
R
echo '{"units":{"a":{"language":"rust","sources":{"a.rs":{}},"crate":{"name":"a","edition":"2021","features":[],"roots":["a::t","a::l","a::r","a::n","a::c","a::ret","a::both"],"files":["a.rs"]}}}}' > click.project.json
go(){ echo "== $1 | $2"; for b in $B; do o=$("$b" verify a.click 2>&1); if [ $? = 0 ]; then echo "  $b: VERIFIED"; else echo "  $b: refused: $(echo "$o" | grep -vE 'refreshing|^assumptions' | sed -n 2,3p | cut -c1-170 | tr '\n' '|')"; fi; done; }
B="$*"
pr(){ # want fn params req stmt claim
printf 'verifying "a.rs";\nfn a::%s(%s) { %s ensures 0 == 0; } by { step_until(statement(%s).entry); have %s by { close(); } step_until(function.exit); close(); }\n' "$2" "$3" "$4" $5 "$6" > a.click; go "$1" "$2 $4 $6"; }
O='w: Option<T>, y: Option<T>'; P='a: Option<T>, y: Option<T>'
b(){ echo "viewable((p as (uint8 *))[$1])"; }
for q in 't<T>|a: Option<T>, y: Option<T>|1|Option<T>' 'l<T>|w: Option<T>, y: Option<T>|2|Option<T>' 'r<T>|w: Result<T, u8>, y: Result<T, u8>|2|Result<T, u8>' 'n<T>|w: Option<Option<T>>, y: Option<Option<T>>|2|Option<Option<T>>'; do
 IFS='|' read f a s ty <<< "$q"
 pr false "$f" "$a" "requires sizeof($ty) == 2;" $s "$(b 2..3)"
 pr false "$f" "$a" "requires sizeof($ty) == 2;" $s "$(b 0..3)"
 pr false "$f" "$a" "" $s "$(b 0..8)"
 pr false "$f" "$a" "" $s "$(b 0..1)"
 pr false "$f" "$a" "requires sizeof($ty) <= 8;" $s "$(b 0..8)"
 pr false "$f" "$a" "requires sizeof($ty) >= 4;" $s "$(b 4..5)"
 pr true "$f" "$a" "requires sizeof($ty) == 2;" $s "$(b 1..2)"
 pr true "$f" "$a" "requires sizeof($ty) >= 16;" $s "$(b 0..16)"
 pr true "$f" "$a" "requires sizeof($ty) >= 16;" $s "$(b 15..16)"
 pr false "$f" "$a" "requires sizeof($ty) >= 4294967296;" $s "$(b 0..0) and 0 == 1"
 pr true "$f" "$a" "" $s "viewable(*p)"
done
C='w: Option<u8>, y: Option<u8>'
pr true c "$C" "" 2 "$(b 1..2)"; pr false c "$C" "" 2 "$(b 2..3)"
wh(){ printf 'verifying "a.rs";\nfn a::%s\n' "$2" > a.click; go "$1" "$2"; }
wh true 'ret<T>(x: Option<T>, y: Option<T>) -> Option<T> { ensures result == y; }'
wh false 'ret<T>(x: Option<T>, y: Option<T>) -> Option<T> { ensures result == x; }'
wh true 'both<T>(x: Option<T>, n: u64, y: Option<T>) -> u64 { ensures result == n; }'
wh false 'both<T>(x: Option<T>, n: u64, y: Option<T>) -> u64 { ensures result == n + 1u64; }'
