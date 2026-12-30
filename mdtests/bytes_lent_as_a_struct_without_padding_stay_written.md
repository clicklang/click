# Bytes lent as a struct without padding stay written

The fields of `struct rc` cover every byte.

```c filename=bytes_lent_as_a_struct_without_padding_stay_written.c
struct rc { int c; int x; };
void cp(struct rc *d);
void g(unsigned char *q);
void cp2(struct rc *d);
void f(unsigned char *o) { cp((struct rc *)(void *)o); }
```

```click
verifying "bytes_lent_as_a_struct_without_padding_stay_written.c";
extern void cp(struct rc* d) { owns *d; }
extern void g(uint8* q) { owns q[0..8]; }
void f(uint8* o) { owns o[0..8]; requires aligned(o, 4); }
```

```expect
pass
```
