# A cell before the pointer is read once written



```c filename=a_cell_before_the_pointer_is_read_once_written.c
int below(int *p) {
    p[-2] = 7;
    return p[-2];
}
```

```click
verifying "a_cell_before_the_pointer_is_read_once_written.c";

int32 below(int32* p) {
    owns uninitialized(p[-2..0]);
    ensures result == 7;
}
```

```expect
pass
```
