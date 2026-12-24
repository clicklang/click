# A string literal may be an external constant array

clang at -O1 and above stores the literal and `text` once, so `same_text` returns
1 there. gcc 13 returns 0. The comparison stays undecided.

```c filename=a_string_literal_may_be_an_external_constant_array.c
const char text[3] = {97, 98, 0};
int same_text(void) {
    const char *literal = "ab";
    return text == literal;
}
```

```click
verifying "a_string_literal_may_be_an_external_constant_array.c";

int32 same_text() { ensures result == 0; }
```

```expect
fail: `ensures result == 0` failed
```
