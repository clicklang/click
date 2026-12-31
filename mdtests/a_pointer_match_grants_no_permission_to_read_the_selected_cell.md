# A pointer match grants no permission to read the selected cell

```c filename=read.c
int read_value(int *p) { return *p; }
```

```click
verifying "read.c";
spec enum Step { Next(int32*), Stay(int32*) }
function observe(p: int32*) -> Step { Step::Next(p) }
int32 read_value(int32* p) {
    requires (match observe(p) { Step::Next(x) => x, Step::Stay(y) => y }) == p;
    ensures true;
}
```

```expect
fail: missing resource fact `views p[0]`
```
