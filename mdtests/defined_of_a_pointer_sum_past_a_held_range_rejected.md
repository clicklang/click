# A held range does not show a sum past its end

`views p[0..4]` reaches `p + 4`. Nothing says that `p + 5` is still in the object.

```c filename=run.c
int g(int *p) { return 0; }
```

```click
verifying "run.c";

int32 g(int32* p) { views p[0..4]; ensures defined(p + 5); }
```

```expect
fail: p + 5
```
