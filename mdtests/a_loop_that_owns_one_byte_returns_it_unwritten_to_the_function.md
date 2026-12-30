# A loop that owns one byte returns it unwritten to the function

`h` may leave `p[0]` unwritten, and the loop holds only that byte. After the loop the
function holds `p[0..n]` again, with `p[0]` as the loop left it.

```c filename=a_loop_that_owns_one_byte_returns_it_unwritten_to_the_function.c
void g(unsigned char *p);
void h(unsigned char *p);
void f(unsigned char *p, int n, int c) { while (1) { if (c) { g(p); } else { h(p); } break; }  }
```

```click
verifying "a_loop_that_owns_one_byte_returns_it_unwritten_to_the_function.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern void g(uint8* p) { owns *p; }
void f(uint8* p, int32 n, int32 c) { owns p[0..n]; requires 3 <= n; requires n <= 1000; } by { loop { decreases 0; owns p[0..1]; initialize by close(); maintain by { branch { true => { step(); } false => { step(); } } step(); } } step_until(function.exit); close(); }
```

```expect
fail: has not initialized every byte of it
```
