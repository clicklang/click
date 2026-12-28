# A held body still owes its quotient's domain

The fold read both cells, but the body does not exclude `-2147483648 / -1`.

```c filename=q.c
int f(int *p) { return 0; }
```

```click
verifying "q.c";

abstract resource tok(k: int32);

resource ratio(p: int32*) {
    owns p[0..2];
    owns tok(p[0] / p[1]);
}

int32 f(int32* p) {
    owns ratio(p);
}
```

```expect
fail: could not evaluate member 2 of composite `ratio`
```
