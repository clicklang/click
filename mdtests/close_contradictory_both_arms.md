# A C branch with no surviving arm owes no join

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

predicate impossible(n: int32) { false }

int demo(int n) {
    requires impossible(n);
    ensures result == 42;
} by {
    branch ensuring { fact n == 2; } {
        true => {
            reveal(impossible(n));
            close();
        }
        false => {
            reveal(impossible(n));
            close();
        }
    }
}
```

```expect
pass
```
