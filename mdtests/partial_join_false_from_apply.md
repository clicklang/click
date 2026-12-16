# Applying a theorem that establishes false retires a returned arm at close

```c filename=id.c
int id(int x, int y) { return x; }
```

```click
verifying "id.c";
theorem impossible(x: int32, y: int32) {
    requires x > 0;
    requires y > 0;
    requires x <= 0 or y <= 0;
    ensures false by { close(); }
}
int32 id(int32 x, int32 y) {
    requires x > 0;
    requires y > 0;
    ensures result == x;
} by {
    step();
    if x <= 0 or y <= 0 { apply(impossible(x, y)); close(); } else {}
    have result == x;
    close();
}
```

```expect
pass
```
