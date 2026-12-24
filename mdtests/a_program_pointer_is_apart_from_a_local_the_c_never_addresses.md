# A pointer the program computes is apart from a local the C never addresses

A parameter, a pointer loaded from memory and a call's result each differ
from `&i`, so a store through one keeps `i`.

```c filename=f.c
int *get(void);

int parameter(int *q) { int i; i = 1; *q = 3; return i; }

int loaded(int **q) { int i; i = 1; **q = 3; return i; }

int returned(void) { int i; int *q; i = 1; q = get(); *q = 3; return i; }

int read_kept(int *q) { int i; int v; v = *q; i = 5; return *q - v + i; }
```

```click
verifying "f.c";

extern int32* get() {
    produces result[0..1];
}

int32 parameter(int32* q) {
    owns q[0..1];
    ensures result == 1;
} by {
    step();
    step();
    have q != &i by { close(); }
    step();
    step();
    close();
}

int32 loaded(int32** q) {
    owns q[0..1];
    owns (*q)[0..1];
    ensures result == 1;
}

int32 returned() {
    ensures result == 1;
}

int32 read_kept(int32* q) {
    views q[0..1];
    ensures result == 5;
}
```

```expect
pass
```
