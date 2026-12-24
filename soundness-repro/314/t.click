verifying "t.c";
import click::separation;
resource lit(p: const uint8*) { owns p[0..1]; }
theorem differ(a: const uint8*, b: const uint8*) {
    requires separate(memory(a[0..1]), memory(b[0..1]));
    ensures address(a) != address(b);
}
int32 same(const uint8* s, const uint8* r) {
    views lit(s); views lit(r);
    requires separate(lit(s), lit(r));
    ensures result == 0;
} by {
    observe(lit(s)); observe(lit(r));
    have contains(lit(r), memory(r[0..1])) by close();
    have contains(lit(s), memory(s[0..1])) by close();
    apply(separation::separate_restrict(lit(s), lit(r), memory(s[0..1]), memory(r[0..1])));
    apply(differ(s, r));
    step_until(function.exit); close();
}
int32 run() { ensures result == 0; } by {
    step(); step(); step(); step();
    fold(lit(p)); fold(lit(q));
    have separate(lit(p), lit(q)) by close();
    step_until(function.exit); close();
}
