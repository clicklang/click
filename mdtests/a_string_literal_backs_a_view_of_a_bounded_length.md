# A string literal backs a view whose length is bounded by a fact

The literal has three bytes, and the caller knows `n <= 3`.

```c filename=a_string_literal_backs_a_view_of_a_bounded_length.c
int look(const unsigned char *s, int n) { return 0; }
int run(int n) { return look((const unsigned char *)"ab", n); }
```

```click
verifying "a_string_literal_backs_a_view_of_a_bounded_length.c";

resource bytes(p: const uint8*, n: int32) { owns p[0..n]; }

int32 look(const uint8* s, int32 n) { views bytes(s, n); ensures result == 0; }
int32 run(int32 n) { requires 0 <= n and n <= 3; ensures result == 0; }
```

```expect
pass
```
