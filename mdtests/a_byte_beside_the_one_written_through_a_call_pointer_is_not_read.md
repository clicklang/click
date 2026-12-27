# A byte beside the one written through a call pointer is not read

`c[2]` is `d[1]`. Nothing writes `d[0]`.

```c filename=a_byte_beside_the_one_written_through_a_call_pointer_is_not_read.c
unsigned char *same(unsigned char *p);
unsigned int f(unsigned char *w, unsigned char x) {
    unsigned char *c = same(w);
    unsigned char *d = same(w + 1);
    c[2] = x;
    return d[0];
}
```

```click
verifying "a_byte_beside_the_one_written_through_a_call_pointer_is_not_read.c";
extern uint8* same(uint8* p) { ensures result == p; }
uint32 f(uint8* w, uint8 x) { consumes uninitialized(w[0..4]); ensures 0 == 0; }
```

```expect
fail: read of uninitialized storage
```
