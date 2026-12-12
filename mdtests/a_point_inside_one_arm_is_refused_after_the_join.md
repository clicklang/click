# A point inside one arm is refused after the join

`r = 2;` runs only in the `true` arm, so its exit is recorded on that arm
alone. After the `branch` joins its arms the point is not kept, and reading
it there is refused naming the join; inside the arm it reads `r == 2`.

```c filename=join.c
int g(int c) {
    int r;
    r = 1;
    if (c) { r = 2; }
    return r;
}
```

```click
verifying "join.c";
int32 g(int32 c) {
    ensures result == 1 or result == 2;
} by {
    step(); step();
    branch {
        true => {
            step();
            have at(statement(2).statement(0).exit, r) == 2 by close();
        }
        false => { }
    }
    have at(statement(2).statement(0).exit, r) == 2 by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: was recorded inside one arm of a branch, so it is not available after the arms join
```
