# A continuing sibling cannot make a nested continuation reachable

```c filename=id.c
int id(int x, int y) { return x; }
```

```click
verifying "id.c";

int32 id(int32 x, int32 y) {
    ensures result == x;
} by {
    step();
    if x == 1 {
        if y == 2 { finish(); close(); } else { finish(); close(); }
        have false;
    } else {}
    close();
}
```

```expect
fail: no `if` arm reaches the continuation
```
