# A proof step reads a static matrix by its own shape

The static hides a global matrix of another shape.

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
    have s[1][0] == 7;
    have s[0][1] == 9;
    if s[1][0] == 7 {
        have 0 == 0;
    } else {
        have 0 == 1;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
