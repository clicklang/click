# A conditional child depends on the entry count

```c filename=read.c
void read_count(int *p, int *x) {}
```

```click
verifying "read.c";
resource cell(x: int32*) { owns *x; }
resource bag(p: int32*, x: int32*) { owns *p; owns *p of cell(x); }

void read_count(int32* p, int32* x) {
    owns bag(p, x);
    owns *x;
    ensures *p == 0;
} by {
    have *p == 0 by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
