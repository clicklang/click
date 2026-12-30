# A nullable output is borrowed when it is given

The caller owns `e` again after the call. A call with null lends nothing.

```c filename=t.c
int parse(int *end, int *flag);
int with(int *flag) { int e = 0; *flag = 1; parse(&e, flag); e = 5; return e; }
int without(int *flag) { return parse(0, flag); }
```

```click
verifying "t.c";

extern int32 parse(int32 *end, int32 *flag) {
    owns *flag;
    if end != 0 {
        owns *end;
    }
    ensures 0 <= result;
}

int32 with(int32 *flag) {
    owns *flag;
    ensures result == 5;
}

int32 without(int32 *flag) {
    owns *flag;
    ensures 0 <= result;
}
```

```expect
pass
```
