# A call returns two equal resources that hide pointers

Each of the two holds a pointer of its own, so the call returns two separate cells.

```c filename=t.c
void g(void);
void f(void) { g(); }
```

```click
verifying "t.c";
resource leaf(p: int32*) { owns p[0..1]; }
resource r(k: int32) { let q: int32* where 0 == 0; owns leaf(q); }
extern void g() {
    owns r(0);
    owns r(0);
}
void f() {
    owns r(0);
    owns r(0);
} by {
    step();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
