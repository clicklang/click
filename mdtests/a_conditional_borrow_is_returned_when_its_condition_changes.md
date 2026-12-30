# A conditional borrow is returned when its condition changes

The condition is read when the call starts. The call then clears the flag, and
the caller still gets `*p` back.

```c filename=t.c
void take(int *p, int *flag);
int g(int *p, int *flag) { *flag = 1; *p = 3; take(p, flag); *p = 4; return *p; }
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

int32 g(int32 *p, int32 *flag) {
    owns *p;
    owns *flag;
    ensures result == 4;
}
```

```expect
pass
```
