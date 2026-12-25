# Bytes lent as a struct are not folded written over its padding

`cp` may leave the padding unwritten, so `by` cannot promise all eight bytes.

```c filename=bytes_lent_as_a_struct_are_not_folded_written_over_its_padding.c
struct rc { char c; int x; };
void cp(struct rc *d);
void g(unsigned char *q);
void cp2(struct rc *d);
void f(unsigned char *o) { cp((struct rc *)(void *)o); }
```

```click
verifying "bytes_lent_as_a_struct_are_not_folded_written_over_its_padding.c";
resource by(o: uint8*) { owns o[0..8]; }
extern void cp(struct rc* d) { owns *d; }
extern void g(uint8* q) { owns q[0..8]; }
void f(uint8* o) { owns by(o); requires aligned(o, 4); } by { unfold(by(o)); step_until(function.exit); fold(by(o)); close(); }
```

```expect
fail: a body that may hold unwritten bytes holds them as `uninitialized(...)`
```
