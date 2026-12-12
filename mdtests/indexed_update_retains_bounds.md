# An indexed update has one access bound and its arithmetic domain

```c filename=update.c
void increment(int32* data, int32 n, int32 i) {
    data[i] += 1;
}
```

```click
verifying "update.c";

void increment(int32* data, int32 n, int32 i) {
    owns data[0..n];
    requires 0 <= i and i < n;
    requires data[i] == 0;
} by {
    step() {
        requires 0 <= i and i < n by close();
        requires defined(data[i] + 1) by close();
    }
    step();
}
```

```expect
pass
```
