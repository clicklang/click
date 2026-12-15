# Partial arms after return

```c filename=partial.c
int by_if(int n, int flag) { return 0; }
int by_cases(int n, int flag) { return 0; }
```

```click
verifying "partial.c";

int32 by_if(int32 n, int32 flag) {
    ensures result == 0;
} by {
    step();
    if flag == 0 {
        if n == 1 { finish(); close(); } else {}
        if n == 2 { finish(); close(); } else {}
    } else {}
    have flag == flag;
    close();
}

int32 by_cases(int32 n, int32 flag) {
    ensures result == 0;
} by {
    step();
    cases {
        flag == 0 => {
            if n == 1 { finish(); close(); } else {}
            if n == 2 { finish(); close(); } else {}
        }
        flag != 0 => {}
    }
    have flag == flag;
    close();
}
```

```expect
pass
```
