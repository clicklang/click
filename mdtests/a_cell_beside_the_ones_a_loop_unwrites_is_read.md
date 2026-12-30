# A cell beside the ones a loop unwrites is read

The function kept `p[2]` while the loop had `p[0..2]`.

```c filename=a_cell_beside_the_ones_a_loop_unwrites_is_read.c
void h(unsigned char *p);
int rd(const unsigned char *p);
void f(unsigned char *p) { h(p); while (1) { h(p + 1); break; } rd(p + 2); }
```

```click
verifying "a_cell_beside_the_ones_a_loop_unwrites_is_read.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern int32 rd(const uint8* p) { views p[0..1]; ensures result == (p[0] as int32); }
void f(uint8* p) { consumes p[0..4]; produces uninitialized(p[0..4]); ensures 0 == 0; } by { step(); loop { decreases 0;  owns p[0..2]; initialize by close(); maintain by { step(); step(); } } step();  step_until(function.exit); close(); }
```

```expect
pass
```
