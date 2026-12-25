# A callee does not view a string literal past its end

`last` would read a byte behind the three bytes of `"ab"`.

```c filename=a_callee_does_not_view_a_string_literal_past_its_end.c
int last(const unsigned char *p, int n) { return p[n - 1]; }
int run(void) { return last((const unsigned char *)"ab", 4); }
```

```click
verifying "a_callee_does_not_view_a_string_literal_past_its_end.c";

int32 last(const uint8* p, int32 n) {
    requires 1 <= n and n <= 100;
    views p[0..n];
    ensures result == p[n - 1];
}
int32 run() { ensures result == result; }
```

```expect
fail: missing resource fact `views
```
