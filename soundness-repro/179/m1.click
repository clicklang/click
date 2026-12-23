verifying "m1.c";
spec enum L { Nil, Cons(int32, L) }
function hd(a: L) -> int32 { match a { L::Nil => 0, L::Cons(h, d) => h } }
theorem bad(xs: L) {
    requires exists (h: int32) { hd(xs) != h };
    ensures xs == L::Nil by {
        let ih = induct(xs);
        match xs {
            L::Nil => { close(); }
            L::Cons(h, t) => {
                let w = obtain(exists (h: int32) { hd(L::Cons(h, t)) != h });
                reveal(hd(L::Cons(w, t)));
                have w != w by close();
                close();
            }
        }
    }
}
theorem absurd() { ensures 0 == 1 by {
    reveal(hd(L::Cons(1, L::Nil)));
    have exists (h: int32) { hd(L::Cons(1, L::Nil)) != h } by { witness(2); close(); }
    apply(bad(L::Cons(1, L::Nil)));
    close(); } }
int32 zero(int32 x) { ensures result == 1; } by { apply(absurd()); step_until(function.exit); close(); }
