# A folded string literal is not separate from part of another

`lit(p)` is folded over the first byte of one `"ab"`, and `q[0..1]` lies in the
other. The two literals may share storage, so the resource and the range are not
two separate members. Were they separate, `run` would verify as returning 0; GCC
and Clang return 1.

A function only views its literals, so the fold is refused before the separation
claim is reached.

```c filename=a_folded_string_literal_is_not_separate_from_part_of_another.c
int same(const unsigned char *s, const unsigned char *r) { return s == r; }
int run(void) { const unsigned char *p = (const unsigned char *)"ab"; const unsigned char *q = (const unsigned char *)"ab"; return same(p, q); }
```

```click
verifying "a_folded_string_literal_is_not_separate_from_part_of_another.c";
import click::separation;
resource lit(p: const uint8*) { owns p[0..1]; }
theorem differ(a: const uint8*, b: const uint8*) {
    requires separate(memory(a[0..1]), memory(b[0..1]));
    ensures address(a) != address(b);
}
int32 same(const uint8* s, const uint8* r) {
    views lit(s); views r[0..1];
    requires separate(lit(s), memory(r[0..1]));
    ensures result == 0;
} by {
    observe(lit(s));
    have contains(lit(s), memory(s[0..1])) by close();
    apply(separation::contains_refl(memory(r[0..1])));
    apply(separation::separate_restrict(lit(s), memory(r[0..1]), memory(s[0..1]), memory(r[0..1])));
    apply(differ(s, r));
    step_until(function.exit); close();
}
int32 run() { ensures result == 0; } by {
    step(); step(); step(); step();
    fold(lit(p));
    have separate(lit(p), memory(q[0..1])) by close();
    step_until(function.exit); close();
}
```

```expect
fail: missing resource fact `owns
```
