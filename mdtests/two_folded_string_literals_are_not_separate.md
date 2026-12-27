# Two string literals are not folded into separate resources

Equal literals can share storage, so `run` can return 1. A folded resource would
hide that its bytes are a literal's.

```c filename=two_folded_string_literals_are_not_separate.c
int same(const unsigned char *s, const unsigned char *r) { return s == r; }
int run(void) {
    const unsigned char *p = (const unsigned char *)"ab";
    const unsigned char *q = (const unsigned char *)"ab";
    return same(p, q);
}
```

```click
import click::separation;

verifying "two_folded_string_literals_are_not_separate.c";

resource first(p: const uint8*) { owns p[0..1]; }

theorem differ(a: const uint8*, b: const uint8*) {
    requires separate(memory(a[0..1]), memory(b[0..1]));
    ensures address(a) != address(b);
}

int32 same(const uint8* s, const uint8* r) {
    views first(s);
    views first(r);
    requires separate(first(s), first(r));
    ensures result == 0;
} by {
    observe(first(s));
    observe(first(r));
    have contains(first(r), memory(r[0..1])) by close();
    have contains(first(s), memory(s[0..1])) by close();
    apply(separation::separate_restrict(first(s), first(r), memory(s[0..1]), memory(r[0..1])));
    apply(differ(s, r));
    step_until(function.exit);
    close();
}

int32 run() { ensures result == 0; } by {
    step();
    step();
    step();
    step();
    fold(first(p));
    fold(first(q));
    have separate(first(p), first(q)) by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: missing resource fact `owns
```
