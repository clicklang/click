# An owned byte is not separate from the byte after a string literal

The byte behind `"ab"` belongs to some other object, which `p` can point to.

```c filename=an_owned_byte_is_not_separate_from_the_byte_after_a_string_literal.c
int run(unsigned char *p) { return (const unsigned char *)p == (const unsigned char *)"ab"; }
```

```click
verifying "an_owned_byte_is_not_separate_from_the_byte_after_a_string_literal.c";

int32 run(uint8* p) { owns p[0..1]; ensures result == result; } by {
    have separate(memory(p[0..1]), memory((run.string_literal(0) as (const uint8 *))[0..4])) by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `separate
```
