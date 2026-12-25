# Bytes lent as a struct are not returned written over its padding

`cp` may leave the three padding bytes of `struct rc` unwritten. The bytes `f` held
written before the call do not speak for them after it.

```c filename=bytes_lent_as_a_struct_are_not_returned_written_over_its_padding.c
struct rc { char c; int x; };
void cp(struct rc *d);
void g(unsigned char *q);
void cp2(struct rc *d);
void f(unsigned char *o) { cp((struct rc *)(void *)o); }
```

```click
verifying "bytes_lent_as_a_struct_are_not_returned_written_over_its_padding.c";
extern void cp(struct rc* d) { owns *d; }
extern void g(uint8* q) { owns q[0..8]; }
void f(uint8* o) { owns o[0..8]; requires aligned(o, 4); }
```

```expect
fail: the function produces `o[0..8]` as initialized memory, but has not initialized every byte of it
```
