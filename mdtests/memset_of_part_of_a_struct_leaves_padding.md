# `memset` of part of a struct leaves padding

`look` may leave the padding of `*s`, bytes 1 to 3, unwritten. `memset` writes only the first three bytes.

```c filename=memset_of_part_of_a_struct_leaves_padding.c
struct pair { char tag; int value; };
void *memset(void *, int, unsigned long);
void look(struct pair *s);
void f(unsigned char *o, struct pair *s) { look(s); memset(s, 0, 3); }
```

```click
verifying "memset_of_part_of_a_struct_leaves_padding.c";
extern void look(struct pair* s) { owns *s; }
resource bytes(o: uint8*) { owns o[0..8]; }
void f(uint8* o, struct pair* s) { requires (s as (uint8*)) == o; requires aligned(o, 4); consumes *s; produces bytes(o); } by { step_until(function.exit); fold(bytes(o)); }
```

```expect
fail: this function has not initialized every byte of it
```
