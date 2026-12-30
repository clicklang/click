# A cell a loop unwrites beside an unwritten one is not read

`p[0]` is unwritten before the loop, so its clause claims nothing of `p[0..2]` and loses
nothing. The function still cannot read `p[1]` on what it held before.

```c filename=a_cell_a_loop_unwrites_beside_an_unwritten_one_is_not_read.c
void h(unsigned char *p);
int rd(const unsigned char *p);
void f(unsigned char *p) { h(p); while (1) { h(p + 1); break; } rd(p + 1); }
```

```click
verifying "a_cell_a_loop_unwrites_beside_an_unwritten_one_is_not_read.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern int32 rd(const uint8* p) { views p[0..1]; ensures result == (p[0] as int32); }
void f(uint8* p) { consumes p[0..4]; produces uninitialized(p[0..4]); ensures 0 == 0; } by { step(); loop { decreases 0;  owns p[0..2]; initialize by close(); maintain by { step(); step(); } } step();  step_until(function.exit); close(); }
```

```expect
fail: but the caller has not initialized
```
