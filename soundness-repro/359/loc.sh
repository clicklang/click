S=/tmp/claude-0/s/591644848745/scratchpad; mkdir -p $S/op4/st10; cd $S/op4/st10; export CLICK_CHARON=/home/user/click/target/charon/debug/charon RUST_MIN_STACK=8388608; O='Option<u32>'
echo '{"units":{"a":{"language":"rust","sources":{"a.rs":{}},"crate":{"name":"a","edition":"2021","features":[],"roots":["a::f","a::rd"],"files":["a.rs"]}}}}' > click.project.json
while IFS='|' read -r body t w; do printf 'pub fn rd(p: &%s) -> %s { *p }\npub fn f(a: %s, y: %s, c: bool) -> %s { %s }\n' "$O" "$O" "$O" "$O" "$O" "$body" > a.rs
for e in "$t" "$w"; do printf 'verifying "a.rs";\nfn a::rd(p: &%s) -> %s { views *p; ensures result == *p; }\nfn a::f(a: %s, y: %s, c: bool) -> %s { ensures %s; }\n' "$O" "$O" "$O" "$O" "$O" "$e" > a.click; r=; for b in "$@"; do o=$($S/click-$b verify a.click 2>&1) && r="$r V" || r="$r r"; done; [ "$e" = "$t" ] && k=true || k=false; m=; case "$k$r" in false*V*) m='<<< HOLE';; esac; echo "$k [$r ] $body | $e $m"; done; done <<'L'
let mut b = a; let p = &b; let t = *p; b = y; let q = &b; *q|result == y|result == a
let mut b = a; rd(&b); b = y; rd(&b)|result == y|result == a
let mut b = a; { let p = &mut b; *p = None; } b = y; rd(&b)|result == y|result == Option<u32>::None
let mut b; b = a; rd(&b); b = y; rd(&b)|result == y|result == a
let mut b = rd(&a); rd(&b); b = rd(&y); rd(&b)|result == y|result == a
let mut b = a; rd(&b); if c { b = y; } rd(&b)|c implies result == y|c implies result == a
let mut b = a; b = y; rd(&b)|result == y|result == a
let mut b = a; rd(&b); b.take(); b = y; rd(&b)|result == y|result == Option<u32>::None
let mut b = a; let mut i = 0u32; while i < 2 { rd(&b); b = y; i += 1; } rd(&b)|true|result == a
L
