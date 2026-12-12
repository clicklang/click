# A function body and its caller use the same computed string view

```c filename=pointer.c
int read_byte(const char *s) { return (unsigned char)s[0]; }
int run(const char *s) { return read_byte(s); }
```

```click
verifying "pointer.c";

function identity(p: uint8*) -> uint8* { p }

int read_byte(const char *s) {
    views click::c::string::cstr_at(identity(s as (const uint8 *)), 1u64);
    ensures result == (s[0] as uint8) as int32;
} by {
    have identity(s as (const uint8 *)) == s as (const uint8 *) by { close(); }
}

int run(const char *s) {
    views click::c::string::cstr_at(s, 1u64);
    ensures result == (s[0] as uint8) as int32;
} by {
    have identity(s as (const uint8 *)) == s as (const uint8 *) by { close(); }
    step();
}
```

```expect
pass
```
