# A comparator restricted to nonnegative keys cannot compare every key

```c filename=limited.c
int limited(int a, int b) {
    return a < b;
}
```

```click
verifying "limited.c";

contract int32 CompareAll(int32 a, int32 b) {
    ensures result != 0 implies a < b;
    ensures result == 0 implies b <= a;
}

int32 limited(int32 a, int32 b) {
    requires a >= 0;
    ensures result != 0 implies a < b;
    ensures result == 0 implies b <= a;
}

theorem all_keys() {
    ensures CompareAll(&limited) by {
        reveal(CompareAll(&limited));
        close();
    }
}
```

```expect
fail: true implies a >= 0
```
