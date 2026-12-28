# A call does not read part of a resource it takes

The call would borrow a byte of `buf4(p)` and own all of it. Opening the resource
supplies one of the two, not both.

```c filename=a_call_does_not_read_part_of_a_resource_it_takes.c
void both(const unsigned char *r, unsigned char *w);
void f(unsigned char *p) { both(p, p); }
```

```click
verifying "a_call_does_not_read_part_of_a_resource_it_takes.c";
resource buf4(p: uint8*) { owns p[0..4]; }
extern void both(const uint8* r, uint8* w) { views r[0..1]; owns w[0..4]; ensures r[0] == old(r[0]); }
void f(uint8* p) { owns buf4(p); ensures p[0] == old(p[0]); } by {
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: 
```
