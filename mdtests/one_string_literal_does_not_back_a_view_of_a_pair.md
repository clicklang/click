# One string literal does not back a view of a pair

A literal's bytes need no owner to be lent, but the two pieces of `pair(p, p)`
are the same byte. `run` returns 1, not 0.

```c filename=one_string_literal_does_not_back_a_view_of_a_pair.c
int same(const unsigned char *s, const unsigned char *r) { return s == r; }
int run(void) { const unsigned char *p = (const unsigned char *)"ab"; return same(p, p); }
```

```click
import click::separation;

verifying "one_string_literal_does_not_back_a_view_of_a_pair.c";

resource pair(p: const uint8*, q: const uint8*) { owns p[0..1]; owns q[0..1]; }

theorem differ(a: const uint8*, b: const uint8*) {
    requires separate(memory(a[0..1]), memory(b[0..1]));
    ensures address(a) != address(b);
}

int32 same(const uint8* s, const uint8* r) {
    views pair(s, r);
    ensures result == 0;
} by {
    observe(pair(s, r));
    have separate(memory(s[0..1]), memory(r[0..1])) by close();
    apply(differ(s, r));
    have address(s) != address(r) by close();
    step_until(function.exit);
    close();
}

int32 run() { ensures result == 0; } by {
    step_until(function.exit);
    close();
}
```

```expect
fail: cannot supply
```
