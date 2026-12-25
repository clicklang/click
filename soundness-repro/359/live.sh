S=/tmp/claude-0/s/591644848745/scratchpad; mkdir -p $S/op4/st7; cd $S/op4/st7; export CLICK_CHARON=/home/user/click/target/charon/debug/charon RUST_MIN_STACK=8388608; O='Option<u32>'
g(){ echo "$2" > a.rs; echo '{"units":{"a":{"language":"rust","sources":{"a.rs":{}},"crate":{"name":"a","edition":"2021","features":[],"roots":["a::f","a::id","a::rd","a::wr"],"files":["a.rs"]}}}}' > click.project.json
cat >> a.rs <<R
pub fn id(y: $O) -> $O { y }
pub fn rd(p: &$O) -> $O { *p }
pub fn wr(p: &mut $O, y: $O) { *p = y; }
R
printf 'verifying "a.rs";\nfn a::id(y: %s) -> %s { ensures result == y; }\nfn a::rd(p: &%s) -> %s { views *p; ensures result == *p; }\nfn a::wr(p: &mut %s, y: %s) { owns *p; ensures *p == y; }\n%s\n' "$O" "$O" "$O" "$O" "$O" "$O" "$3" > a.click
r=; for b in $B; do o=$($S/click-$b verify a.click 2>&1) && r="$r V" || r="$r r"; done; echo "$1 [$r ] $2 || $3" | cut -c1-260; case "$1$r" in true*r) echo "$o" | grep -vE 'refresh|^ *$' | head -5 | cut -c1-240;; false*V) echo '<<< HOLE';; esac; }
B="$*"
S1="fn a::f(x: &[u8], z: &[u8], y: $O, a: $O) -> $O"; R1="pub fn f(x: &[u8], z: &[u8], y: $O, mut a: $O) -> $O"
for q in 'true y' 'false old(a)'; do set -- $q
g $1 "$R1 { a = y; let q = &a; *q }" "$S1 { ensures result == $2; }"
g $1 "$R1 { let k = x.len(); a = y; rd(&a) }" "$S1 { ensures result == $2; }"
g $1 "$R1 { a = id(y); rd(&a) }" "$S1 { ensures result == $2; }"
g $1 "$R1 { let mut b = a; let q = &y; b = *q; let s = &b; *s }" "$S1 { ensures result == $2; }"
S2="fn a::f(x: &$O, z: &mut $O, y: $O, a: $O) -> $O"; R2="pub fn f(x: &$O, z: &mut $O, y: $O, mut a: $O) -> $O"
g $1 "$R2 { a = y; let q = &a; *q }" "$S2 { owns *z; ensures result == $2; }"
g $1 "$R2 { a = *x; *z = a; a = y; *z = a; rd(z) }" "$S2 { owns *z; ensures result == $2; }"
g $1 "$R2 { let s = &y; a = *s; wr(z, a); rd(&a) }" "$S2 { owns *z; ensures result == $2; }"
g $1 "$R1 { let mut k = Some(1u32); let q = &mut k; a = y; *q = a; rd(&k) }" "$S1 { ensures result == $2; }"
g $1 "$R1 { let t = rd(&id(y)); t }" "$S1 { ensures result == $2; }"
done
