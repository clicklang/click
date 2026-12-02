# A finishing loop guard leaves a surrounding C branch

```c filename=finish_nested_branch.c
int finish_nested_branch(int flag, int route) {
    if (route != 0) {
        while (flag != 0) {
            break;
        }
    } else {
        flag = flag;
    }
    return flag;
}
```

```click
verifying "finish_nested_branch.c";

int32 finish_nested_branch(int32 flag, int32 route) {
    ensures result == flag;
} by {
    branch ensuring {} {
        true => {
            loop {
                decreases 0;
                maintain by { step(); }
                otherwise {
                    finish();
                    step();
                    have result == 0 by close();
                    close();
                }
            }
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
