From lane 5's message (it ran this on master; not rerun here).

`f(b, &s, &s, b)` with `b` unwritten returns 0 with clang -O1 to -O3; Click
proves 1.

```c
int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned char *z);
/* int r = z[1]; count `r < 128` and `r >= 128` */
```

```click
requires pp[0] == p;
requires qq == pp;
requires z == qq[0];
owns uninitialized(p[0..4]);
owns pp[0..1];
ensures result == 1;
```
