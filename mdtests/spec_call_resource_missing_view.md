# Pointer equality alone cannot supply a computed string view

```c filename=pointer.c
int read_byte(const char *s);
int run(const char *s) { return read_byte(s); }
```

```click
verifying "pointer.c";

function identity(p: uint8*) -> uint8* { p }

extern int read_byte(const char *s) {
    views click::c::string::cstr_at(identity(s as (const uint8 *)), 1u64);
    ensures result == 1;
}

int run(const char *s) {
    ensures result == 1;
} by {
    have identity(s as (const uint8 *)) == s as (const uint8 *) by { close(); }
    step();
}
```

```expect
fail: cannot supply `views cstr_at(identity(s), 1u64)`
```
