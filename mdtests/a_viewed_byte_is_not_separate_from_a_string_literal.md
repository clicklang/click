# A viewed byte is not separate from a string literal

A caller can pass the literal itself, or one stored with it, as `p`.

```c filename=a_viewed_byte_is_not_separate_from_a_string_literal.c
int run(const unsigned char *p) { return p == (const unsigned char *)"ab"; }
```

```click
verifying "a_viewed_byte_is_not_separate_from_a_string_literal.c";

int32 run(const uint8* p) { views p[0..1]; ensures result == result; } by {
    have separate(memory(p[0..1]), memory((run.string_literal(0) as (const uint8 *))[0..3])) by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `separate
```
