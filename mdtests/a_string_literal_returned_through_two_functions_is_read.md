# A string literal returned through two functions is read

`run` calls only `outer`, whose contract names the literal of `inner`.

```c filename=a_string_literal_returned_through_two_functions_is_read.c
const unsigned char *inner(void) { return (const unsigned char *)"ab"; }
const unsigned char *middle(void) { return inner(); }
const unsigned char *outer(void) { return middle(); }
int run(void) { return outer()[1]; }
```

```click
verifying "a_string_literal_returned_through_two_functions_is_read.c";

const uint8* inner() { ensures result == inner.string_literal(0) as (const uint8 *); }
const uint8* middle() { ensures result == inner.string_literal(0) as (const uint8 *); }
const uint8* outer() { ensures result == inner.string_literal(0) as (const uint8 *); }
int32 run() { ensures result == 98; }
```

```expect
pass
```
