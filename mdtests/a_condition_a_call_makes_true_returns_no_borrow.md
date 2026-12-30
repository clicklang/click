# A condition a call makes true returns no borrow

The flag was zero when the call started, so the call took nothing. Setting it
gives the caller no `*p`.

```c filename=t.c
void take(int *p, int *flag);
int f(int *p, int *flag) { *flag = 0; take(p, flag); return *p; }
```

```click
verifying "t.c";

extern void take(int32 *p, int32 *flag) {
    owns *flag;
    if *flag != 0 {
        owns *p;
    }
    ensures *flag == 1 - old(*flag);
}

int32 f(int32 *p, int32 *flag) {
    owns *flag;
    ensures true;
}
```

```expect
fail: missing resource fact `views p[0]`
```
