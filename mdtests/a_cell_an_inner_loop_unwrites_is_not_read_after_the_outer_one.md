# A cell an inner loop unwrites is not read after the outer one

Neither exit gives the function back a written `p[1]`.

```c filename=a_cell_an_inner_loop_unwrites_is_not_read_after_the_outer_one.c
void h(unsigned char *p);
int rd(const unsigned char *p);
void f(unsigned char *p) { h(p); while (1) { while (1) { h(p + 1); break; } break; } rd(p + 1); }
```

```click
verifying "a_cell_an_inner_loop_unwrites_is_not_read_after_the_outer_one.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern int32 rd(const uint8* p) { views p[0..1]; ensures result == (p[0] as int32); }
void f(uint8* p) { consumes p[0..4]; produces uninitialized(p[0..4]); ensures 0 == 0; } by { step(); loop { decreases 0; owns p[0..3]; initialize by close(); maintain by { loop { decreases 0;  owns p[0..2]; initialize by close(); maintain by { step(); step(); } }  step(); } } step();  step_until(function.exit); close(); }
```

```expect
fail: but the caller has not initialized
```
