# The second postcondition fails only on the nested departure

```c filename=id.c
int id(int x, int y) { return x; }
```

```click
verifying "id.c";

int32 id(int32 x, int32 y) {
    ensures result == x;
    ensures x != 1 or y != 2;
} by {
    step();
    if x == 1 {
        if y == 2 { finish(); close(); close(); } else {}
    } else {}
    close();
    close();
}
```

```expect
fail: `ensures x != 1 or y != 2` failed
```
