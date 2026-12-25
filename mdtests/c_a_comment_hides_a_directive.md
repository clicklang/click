# a comment that opens after code hides a directive

The comment opens on a line that starts with a declaration and covers the
`#define`, so `EXTRA` is undefined.

```c filename=c_a_comment_hides_a_directive.c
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
verifying "c_a_comment_hides_a_directive.c";

int f() { ensures result == 1; }
```

```expect
pass
```
