verifying "t.c";
import click::integer;
import click::separation;
theorem same_target(a: uint64*, b: uint64*, c: uint64*) {
    requires c == a;
    requires c == b;
    ensures a == b by { rewrite(a, c); close(); }
}
theorem distinct_ok(p: uint64*) { ensures p + 1u64 != p by { apply(separation::distinct_elements<uint64, uint64>(p, 1u64, 0u64)); close(); } }
int32 f(uint64 *p) { ensures result == 0; }
