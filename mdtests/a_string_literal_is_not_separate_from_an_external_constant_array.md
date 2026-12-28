# A string literal is not separate from an external constant array

clang at -O1 and above stores the literal and `text` once, so `both` returns 1
there.

```c filename=a_string_literal_is_not_separate_from_an_external_constant_array.c
const char text[3] = {97, 98, 0};
int same(const char *a, const char *b) { return a == b; }
int both(void) { return same(text, "ab"); }
```

```click
verifying "a_string_literal_is_not_separate_from_an_external_constant_array.c";

int32 same(const char *a, const char *b) {
    requires separate(memory(a[0..3]), memory(b[0..3]));
    ensures result == 0;
}

int32 both() { ensures result == 0; }
```

```expect
fail: separate(memory(
```
