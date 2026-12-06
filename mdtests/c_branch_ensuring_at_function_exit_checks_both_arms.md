# Each returning arm must establish the C branch interface

```c filename=sign.c
int sign(int x) {
    if (x < 0) {
        return -1;
    } else {
        return 1;
    }
}
```

```click
verifying "sign.c";

int sign(int x) {
    ensures result == -1 or result == 1;
} by {
    branch ensuring { fact result == -1; } {
        true => { step_until(function.exit); }
        false => { step_until(function.exit); }
    }
    close();
}
```

```expect
fail: `branch ensuring` did not establish fact
```
