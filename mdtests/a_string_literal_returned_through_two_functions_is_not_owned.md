# A string literal returned through two functions is not owned

`run` would write to the literal of `inner`.

```c filename=a_string_literal_returned_through_two_functions_is_not_owned.c
const unsigned char *inner(void) { return (const unsigned char *)"ab"; }
const unsigned char *outer(void) { return inner(); }
int run(void) { unsigned char *p = (unsigned char *)outer(); p[0] = 7; return p[0]; }
```

```click
verifying "a_string_literal_returned_through_two_functions_is_not_owned.c";

const uint8* inner() { ensures result == inner.string_literal(0) as (const uint8 *); }
const uint8* outer() { ensures result == inner.string_literal(0) as (const uint8 *); }
int32 run() { ensures result == 7; }
```

```expect
fail: missing resource fact `owns
```
