# A loop can write a local through an address held in an integer

`a` holds the address of `x`, so the loop forgets `x` and the invariant says
what every pass leaves there. `y` keeps its value.

```c filename=integer_address.c
int32 f(int32 n) {
    int32 x = 1;
    int32 y = 3;
    unsigned long a = (unsigned long)&x;
    int32 i = 0;
    while (i < n) {
        *((int32*)a) = 7;
        i++;
    }
    return x + y;
}
```

```click
verifying "integer_address.c";

int32 f(int32 n) {
    requires 0 <= n and n <= 5;
    ensures result == 4 or result == 10;
} by {
    step_until(loop(0).entry);
    loop {
        invariant x == 1 or x == 7;
        invariant 0 <= i and i <= n;
        decreases n - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
