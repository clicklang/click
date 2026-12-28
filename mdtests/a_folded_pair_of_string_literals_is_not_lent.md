# A folded pair of string literals is not lent

The function only views its literals, so it cannot fold them into a resource
that owns both, whose pieces a callee would take to be separate.

```c filename=a_folded_pair_of_string_literals_is_not_lent.c
int same(const unsigned char *s, const unsigned char *r) { return s == r; }
int run(void) { const unsigned char *p = (const unsigned char *)"ab"; const unsigned char *q = (const unsigned char *)"ab"; return same(p, q); }
```

```click
import click::separation;

verifying "a_folded_pair_of_string_literals_is_not_lent.c";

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
    step();
    step();
    step();
    step();
    fold(pair(p, q));
    step_until(function.exit);
    close();
}
```

```expect
fail: missing resource fact `owns
```
