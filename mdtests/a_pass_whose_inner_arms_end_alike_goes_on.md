# A pass whose inner arms end alike goes on

The store writes `p[2]` again in every pass, whatever the first arm did.

```c filename=a_pass_whose_inner_arms_end_alike_goes_on.c
void unwrite(unsigned char *q);
int look(const unsigned char *q);
void f(unsigned char *p, int c, int d, int e) { int j = 0; while (j < 3) { if (c) { unwrite(p); } else { } p[2] = 7; if (e) { if (d) { } else { look(p); } } else { } j = j + 1; } }
```

```click
verifying "a_pass_whose_inner_arms_end_alike_goes_on.c";
extern void unwrite(uint8* q) { consumes q[2..3]; produces uninitialized(q[2..3]); ensures 0 == 0; }
extern int32 look(const uint8* q) { views q[2..3]; ensures result == (q[2] as int32); }
void f(uint8* p, int32 c, int32 d, int32 e) { owns p[0..4]; ensures 0 == 0; } by { step(); step(); loop { decreases 3 - j; invariant 0 <= j and j <= 3; owns p[2..3]; initialize by close(); maintain by { branch { true => { step(); } false => { } } step(); branch { true => { branch { true => { } false => { step(); } } } false => { } } step(); close(); } } step_until(function.exit); close(); }
```

```expect
pass
```
