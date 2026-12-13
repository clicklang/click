# A known guard selects the pointer arm

Each C return path determines which arm the comparison must use.

```c filename=pointer_conditional_selected.c
int *pick(int flag, int *p, int *q) { return flag ? p : q; }
```

```click
verifying "pointer_conditional_selected.c";

int32* pick(int32 flag, int32* p, int32* q) {
    ensures result == (if flag == 0 { q } else { p });
}
```

```expect
pass
```
