# A byte written through one call pointer is read through another

`c` is `w` and `d` is `w + 1`, each known only from what a call ensures, so
`d[1]` is the element `c[2]` wrote.

```c filename=a_byte_written_through_one_call_pointer_is_read_through_another.c
unsigned char *same(unsigned char *p);
unsigned int f(unsigned char *w, unsigned char x) {
    unsigned char *c = same(w);
    unsigned char *d = same(w + 1);
    c[2] = x;
    return d[1];
}
```

```click
verifying "a_byte_written_through_one_call_pointer_is_read_through_another.c";
extern uint8* same(uint8* p) { ensures result == p; }
uint32 f(uint8* w, uint8 x) { consumes uninitialized(w[0..4]); ensures result == (x as uint32); }
```

```expect
pass
```
