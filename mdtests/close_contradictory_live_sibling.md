# The surviving branch still owes the postcondition

```c filename=demo.c
int demo(int n) {
    if (n != 0) {
        return 1;
    }
    return 0;
}
```

```click
verifying "demo.c";
predicate is_zero(n: int32) { n == 0 }
int demo(int n) {
    requires is_zero(n);
    ensures result == 1;
} by {
    branch {
        true => {
            reveal(is_zero(n));
            have false by close();
            close();
        }
        false => {}
    }
    step();
    close();
}
```

```expect
fail: result == 1
```
