# A byte pointer a call returned steps within its block

`id` returns `g`, whose 8 bytes bound the byte step.

```c filename=t.c
int *id(int *q) { return q; }

int g[2];

int step(int i) {
    int *r = id(g);
    unsigned char *b = (unsigned char *)(void *)r;
    unsigned char *e = b + i;
    return 0;
}
```

```click
verifying "t.c";
int32* id(int32* q) { ensures result == q; }
int32 step(int32 i) {
    requires 0 <= i;
    requires i <= 8;
    ensures result == 0;
}
```

```expect
pass
```
