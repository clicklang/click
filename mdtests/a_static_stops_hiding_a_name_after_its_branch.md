# A static stops hiding a name after its branch

After the `if`, `count` is the local again, whichever branch ran, and `old`
reads the global in the branch where a static hides it.

```c filename=a_static_stops_hiding_a_name_after_its_branch.c
int total;

int f(int n) {
    int count;
    count = 5;
    if (n == 1) {
        static int count;
        static int total;
        int z;
        count = 8;
        z = 1;
    } else {
        count = 6;
    }
    return count;
}
```

```click
verifying "a_static_stops_hiding_a_name_after_its_branch.c";

int32 f(int32 n) {
    owns count;
    views total;
    requires total == 9;
    ensures n == 1 implies result == 5;
    ensures n != 1 implies result == 6;
} by {
    step();
    step();
    if n == 1 {
        step();
        step();
        step();
        step();
        step();
        have count == 8;
        have old(total) == 9;
        step();
        have count == 5;
        have total == 9;
        step();
    } else {
        step();
        step();
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
