# A proof step does not read a static matrix by the hidden global's shape

With the global's three columns, `s[0][2]` would be the static's `s[1][0]`.

```c filename=matrix.c
int s[2][3];

int f(int n) {
    {
        static int s[3][2];
        s[1][0] = 7;
        s[0][1] = 9;
        n = 3;
    }
    n = 4;
    return 0;
}
```

```click
verifying "matrix.c" as file;

int32 f(int32 n) {
    owns file::f::s[0..6];
    ensures result == 0;
} by {
    step();
    step();
    step();
    have s[0][1] == 7;
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `s[0][1] == 7`
```
