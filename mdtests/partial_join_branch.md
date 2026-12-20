# A nested finish can leave a bounded C arm

```c filename=branch_arm_finish.c
int pick(int flag) {
    int value;
    if (flag) {
        value = 1;
    } else {
        value = 0;
    }
    return value;
}
```

```click
verifying "branch_arm_finish.c";

int32 pick(int32 flag) {
    ensures true;
} by {
    step();
    branch {
        true => {
            if flag == 1 { finish(); step(); step(); close(); } else {}
            step();
        }
        false => { step(); }
    }
    step();
    close();
}
```

```expect
pass
```
