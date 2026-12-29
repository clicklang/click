# A cell unwritten before two equal arms is not read after them

The second branch changes nothing, and says nothing of `p[0]`.

```c filename=a_cell_unwritten_before_two_equal_arms_is_not_read_after_them.c
void h(unsigned char *p);
int rd(const unsigned char *p);
void f(unsigned char *p, int c, int d) { if (c) { h(p); } else { } if (d) { rd(p + 1); } else { } rd(p); }
```

```click
verifying "a_cell_unwritten_before_two_equal_arms_is_not_read_after_them.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern int32 rd(const uint8* p) { views p[0..1]; ensures result == (p[0] as int32); }
void f(uint8* p, int32 c, int32 d) { consumes p[0..4]; produces uninitialized(p[0..4]); ensures 0 == 0; } by { branch { true => { step(); } false => { } } branch { true => { step(); } false => { } } step();  step_until(function.exit); close(); }
```

```expect
fail: but the caller has not initialized
```
