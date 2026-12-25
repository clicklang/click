# A `viewable` claim must lie inside the memory the resource holds

```c filename=run.c
void run(int *p) { }
```

```click
verifying "run.c";

resource r(p: int32*, n: int32) {
    owns p[0..n];
    fact 0 <= n and n < 10;
    fact viewable(p[0..n + 1]);
}

void run(int32* p) {
    owns r(p, 2);
}
```

```expect
fail: fact claims `viewable(p[0..(n + 1)])` without a covering contained memory resource
```
