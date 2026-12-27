# A callee does not view a string literal up to an unbounded length

Nothing places `n` inside the three bytes of `"ab"`.

```c filename=a_callee_does_not_view_a_string_literal_past_an_unbounded_length.c
int last(const unsigned char *p, int n) { return p[n - 1]; }
int run(int n) { return last((const unsigned char *)"ab", n); }
```

```click
verifying "a_callee_does_not_view_a_string_literal_past_an_unbounded_length.c";

int32 last(const uint8* p, int32 n) {
    requires 1 <= n and n <= 100;
    views p[0..n];
    ensures result == p[n - 1];
}
int32 run(int32 n) { requires 1 <= n and n <= 4; ensures result == result; }
```

```expect
fail: missing resource fact `views
```
