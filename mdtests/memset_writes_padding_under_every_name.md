# `memset` writes padding under every name

`look` may leave the padding of `*s` unwritten. `memset` writes all of `*s`, so the bytes at the equal pointer `o` are written too.

```c filename=memset_writes_padding_under_every_name.c
struct pair { char tag; int value; };
void *memset(void *, int, unsigned long);
void look(struct pair *s);
void f(unsigned char *o, struct pair *s) { look(s); memset(s, 0, 8); }
```

```click
verifying "memset_writes_padding_under_every_name.c";
extern void look(struct pair* s) { owns *s; }
resource bytes(o: uint8*) { owns o[0..8]; }
void f(uint8* o, struct pair* s) { requires (s as (uint8*)) == o; requires aligned(o, 4); consumes *s; produces bytes(o); } by { step_until(function.exit); fold(bytes(o)); }
```

```expect
pass
```
