# A C branch interface at function exit

Both returns must establish the written interface before the tactics after
the branch can use it.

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
    branch ensuring { fact result == -1 or result == 1; } {
        true => { step_until(function.exit); }
        false => { step_until(function.exit); }
    }
    close();
}
```

```expect
pass
```
