# A cell a loop unwrites under another name is not read

`q` is `p`, so the loop had `p[1]` too.

```c filename=a_cell_a_loop_unwrites_under_another_name_is_not_read.c
void h(unsigned char *p);
int rd(const unsigned char *p);
void f(unsigned char *p, unsigned char *q) { h(p); while (1) { h(q + 1); break; } rd(p + 1); }
```

```click
verifying "a_cell_a_loop_unwrites_under_another_name_is_not_read.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern int32 rd(const uint8* p) { views p[0..1]; ensures result == (p[0] as int32); }
void f(uint8* p, uint8* q) { consumes p[0..4]; produces uninitialized(p[0..4]); requires p == q; ensures 0 == 0; } by { step(); loop { decreases 0;  owns q[0..2]; initialize by close(); maintain by { step(); step(); } } step();  step_until(function.exit); close(); }
```

```expect
fail: but the caller has not initialized
```
