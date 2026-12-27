# A function does not hand its string literal to the caller as owned

With ownership the caller could store to the literal, which is undefined and
stops the program (C11 6.4.5p7).

```c filename=a_returned_string_literal_is_not_owned.c
unsigned char *text(void) { return (unsigned char *)"ab"; }
int run(void) {
    unsigned char *p = text();
    p[0] = 7;
    return p[0];
}
```

```click
verifying "a_returned_string_literal_is_not_owned.c";

uint8* text() { produces result[0..1]; }
int32 run() { ensures result == 7; }
```

```expect
fail: missing resource fact `owns
```
