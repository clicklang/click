# A cell written after two equal arms is read

The store writes what `h` may have left unwritten.

```c filename=a_cell_written_after_two_equal_arms_is_read.c
void h(unsigned char *p);
int rd(const unsigned char *p);
void f(unsigned char *p, int c, int d) { if (c) { h(p); } else { } if (d) { rd(p + 1); } else { } p[0] = 1; rd(p); }
```

```click
verifying "a_cell_written_after_two_equal_arms_is_read.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern int32 rd(const uint8* p) { views p[0..1]; ensures result == (p[0] as int32); }
void f(uint8* p, int32 c, int32 d) { consumes p[0..4]; produces uninitialized(p[0..4]); ensures 0 == 0; } by { branch { true => { step(); } false => { } } branch { true => { step(); } false => { } } step(); step();  step_until(function.exit); close(); }
```

```expect
pass
```
