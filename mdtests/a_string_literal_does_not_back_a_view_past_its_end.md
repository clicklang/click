# A string literal does not back a view that may pass its end

The literal has three bytes, but `n` may be 4.

```c filename=a_string_literal_does_not_back_a_view_past_its_end.c
int look(const unsigned char *s, int n) { return 0; }
int run(int n) { return look((const unsigned char *)"ab", n); }
```

```click
verifying "a_string_literal_does_not_back_a_view_past_its_end.c";

resource bytes(p: const uint8*, n: int32) { owns p[0..n]; }

int32 look(const uint8* s, int32 n) { views bytes(s, n); ensures result == 0; }
int32 run(int32 n) { requires 0 <= n and n <= 4; ensures result == 0; }
```

```expect
fail: cannot supply `views bytes
```
