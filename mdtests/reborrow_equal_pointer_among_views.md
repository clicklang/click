# An unrelated string view does not hide a reborrow through an equal pointer

```c filename=read.c
int read_one(const char *s);
int run(const char *s, const char *t) { return read_one(s); }
```
```click
import click::c::string;
verifying "read.c";
function id(p: uint8*) -> uint8* { p }
extern int read_one(const char *s) {
    views string::cstr_at(id(s as (const uint8 *)), 1u64);
    ensures result == 1;
}
int run(const char *s, const char *t) {
    views string::cstr_at(s, 1u64);
    views string::cstr_at(t, 1u64);
    ensures result == 1;
} by {
    have id(s as (const uint8 *)) == s as (const uint8 *) by { close(); }
    step();
    step();
    close();
}
```

```expect
pass
```
