# A string literal stored through an out-parameter is not owned

Two calls store the same literal, so the two pointers are equal.

```c filename=a_string_literal_stored_through_an_out_parameter_is_not_owned.c
void text(unsigned char **out) { *out = (unsigned char *)"ab"; }
int run(void) {
    unsigned char *p = 0;
    unsigned char *q = 0;
    text(&p);
    text(&q);
    return p == q;
}
```

```click
verifying "a_string_literal_stored_through_an_out_parameter_is_not_owned.c";

void text(uint8** out) { owns *out; produces (*out)[0..1]; }
int32 run() { ensures result == 0; }
```

```expect
fail: missing resource fact `owns
```
