# Different execution points cannot join even at the end of a proof
```c filename=probe.c
int probe(int x) {
    int y = x;
    y = 0;
    return y;
}
```
```click
verifying "probe.c";
int probe(int x) {
    ensures result == 0;
} by {
    if x < 0 { step(); } else {}
}
```

```expect
fail: end at different program points
```
