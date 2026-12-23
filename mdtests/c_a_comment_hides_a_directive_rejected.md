# a directive inside a comment has no effect

The false twin of `c_a_comment_hides_a_directive.md`: 2 is the value if the
commented `#define` were obeyed.

```c filename=c_a_comment_hides_a_directive_rejected.c
int f(void) {
    int x = 1; /* The next line is text:
#define EXTRA 1
    */
#ifdef EXTRA
    x = 2;
#endif
    return x;
}
```

```click
verifying "c_a_comment_hides_a_directive_rejected.c";

int f() { ensures result == 2; }
```

```expect
fail: 1 == 2
```
