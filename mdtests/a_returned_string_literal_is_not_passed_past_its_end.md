# A returned string literal is not passed to a view past its end

`first` views three bytes, and only two follow `p + 1`.

```c filename=a_returned_string_literal_is_not_passed_past_its_end.c
const unsigned char *name(void) { return (const unsigned char *)"ab"; }
int first(const unsigned char *p) { return p[0]; }
int run(void) { const unsigned char *p = name(); return first(p + 1); }
```

```click
verifying "a_returned_string_literal_is_not_passed_past_its_end.c";

const uint8* name() { ensures result == name.string_literal(0) as (const uint8 *); }
int32 first(const uint8* p) { views p[0..3]; ensures result == p[0]; }
int32 run() { ensures result == 98; }
```

```expect
fail: cannot supply `views
```
