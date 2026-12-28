# An owned byte is separate from a string literal

Nothing owns a literal, so `p` does not point into it.

```c filename=an_owned_byte_is_separate_from_a_string_literal.c
int run(unsigned char *p) {
    const unsigned char *q = (const unsigned char *)"ab";
    return (const unsigned char *)p == q;
}
```

```click
verifying "an_owned_byte_is_separate_from_a_string_literal.c";

int32 run(uint8* p) { owns p[0..1]; ensures result == 0; } by {
    have separate(memory(p[0..1]), memory((run.string_literal(0) as (const uint8 *))[0..3])) by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
