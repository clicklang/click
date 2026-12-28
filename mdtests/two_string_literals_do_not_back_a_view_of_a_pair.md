# Two string literals do not back a view of a pair

Equal literals can share storage ([`equal_string_literals_are_not_separate.md`](equal_string_literals_are_not_separate.md)),
and with gcc and clang `run` returns 1. The two pieces of `pair` would tell
`same` that they are separate.

```c filename=two_string_literals_do_not_back_a_view_of_a_pair.c
int same(const unsigned char *s, const unsigned char *r) { return s == r; }
int run(void) { return same((const unsigned char *)"ab", (const unsigned char *)"ab"); }
```

```click
import click::separation;

verifying "two_string_literals_do_not_back_a_view_of_a_pair.c";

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
fail: a composite view cannot join pieces of two string literals
```
