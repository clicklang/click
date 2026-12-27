# Bytes lent as a struct are not passed on written over its padding

`g` may read every byte it takes, the padding `cp` may have left unwritten included.

```c filename=bytes_lent_as_a_struct_are_not_passed_on_written_over_its_padding.c
struct rc { char c; int x; };
void cp(struct rc *d);
void g(unsigned char *q);
void cp2(struct rc *d);
void f(unsigned char *o) { cp((struct rc *)(void *)o); g(o); }
```

```click
verifying "bytes_lent_as_a_struct_are_not_passed_on_written_over_its_padding.c";
extern void cp(struct rc* d) { owns *d; }
extern void g(uint8* q) { owns q[0..8]; }
void f(uint8* o) { owns o[0..8]; requires aligned(o, 4); }
```

```expect
fail: resource clause 1 of 1 holds its range as initialized
```
