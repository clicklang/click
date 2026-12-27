# A loop calls a function on each written element

`g` borrows `p[j]` and hands it back written. Each pass ends with the range in three
pieces, all written.

```c filename=a_loop_calls_a_function_on_each_written_element.c
void h(unsigned char *p);
void g(unsigned char *p);
void f(unsigned char *p, int n, int c) { int j; j = 0; while (j < n) { g(p + j); j = j + 1; } }
unsigned char top(void) { unsigned char a[3]; a[0]=1; a[1]=1; a[2]=1; f(a, 3, 1); return a[0]; }
```

```click
verifying "a_loop_calls_a_function_on_each_written_element.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern void g(uint8* p) { owns *p; }
void f(uint8* p, int32 n, int32 c) { owns p[0..n]; requires 3 <= n; requires n <= 1000; } by { step_until(loop(0).entry); loop { decreases to_integer(n) - to_integer(j); invariant 0 <= j and j <= n; owns p[0..n]; initialize by close(); maintain by { step();  step(); close(); } } step_until(function.exit); close(); }
uint8 top() { ensures 0 == 0; }
```

```expect
pass
```
