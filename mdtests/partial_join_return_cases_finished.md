# A continuing sibling cannot make a nested continuation reachable

```c filename=id.c
int id(int x, int y) { return x; }
```

```click
verifying "id.c";

int32 id(int32 x, int32 y) {
    requires y == 2 or y == 3;
    ensures result == x;
} by {
    step();
    if x == 1 {
        cases {
            y == 2 => { finish(); close(); }
            y == 3 => { finish(); close(); }
        }
        have false;
    } else {}
    close();
}
```

```expect
fail: no `cases` arm reaches the continuation
```
