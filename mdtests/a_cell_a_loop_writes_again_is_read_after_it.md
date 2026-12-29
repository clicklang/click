# A cell a loop writes again is read after it

`s` writes what `h` may have left unwritten.

```c filename=a_cell_a_loop_writes_again_is_read_after_it.c
void h(unsigned char *p);
void s(unsigned char *p);
int rd(const unsigned char *p);
void f(unsigned char *p) { h(p); while (1) { h(p + 1); s(p + 1); break; } rd(p + 1); }
```

```click
verifying "a_cell_a_loop_writes_again_is_read_after_it.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern void s(uint8* p) { consumes uninitialized(p[0..1]); produces p[0..1]; ensures 0 == 0; }
extern int32 rd(const uint8* p) { views p[0..1]; ensures result == (p[0] as int32); }
void f(uint8* p) { consumes p[0..4]; produces uninitialized(p[0..4]); ensures 0 == 0; } by { step(); loop { decreases 0;  owns p[0..2]; initialize by close(); maintain by { step(); step(); step(); } } step();  step_until(function.exit); close(); }
```

```expect
pass
```
