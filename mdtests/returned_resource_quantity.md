# A counted member transfers through an ordinary resource

`pack` establishes the bound on its result by returning a bundle. A second
helper can borrow the bundle even if the count might be zero. At zero the
caller can keep a separate owner of the integer.

The last caller receives a positive number of tickets. Each ticket has a
nonnegative number of credits even if the total cannot be represented as
an `int32`.

```c filename=transfer.c
int pack(int *p, int n) { return n; }
void inspect(int *p, int n) { }
int relay(int *p, int n) {
    int r = pack(p, n);
    inspect(p, r);
    return r;
}
int keep(int *p) {
    *p = 37;
    inspect(p, 0);
    return *p;
}
void one(int *p) { }
void forward_one(int *p) { one(p); }
int next(int n, int amount) { return n; }
int caller(int n, int amount) { return next(n, amount); }
```

```click
verifying "transfer.c";
resource cell(p: int32*) { owns *p; }
resource bundle(p: int32*, n: int32) { owns n of cell(p); }
resource single(p: int32*) { owns 1 of cell(p); }

int32 pack(int32* p, int32 n) {
    consumes n of cell(p);
    produces bundle(p, result);
} by {
    fold(bundle(p, n));
    step();
    close();
}

void inspect(int32* p, int32 n) { owns bundle(p, n); }

int32 relay(int32* p, int32 n) {
    consumes n of cell(p);
    produces bundle(p, result);
    ensures 0 <= result;
}

int32 keep(int32* p) {
    owns bundle(p, 0);
    owns *p;
    ensures result == 37;
}

void one(int32* p) { owns single(p); }
void forward_one(int32* p) { owns single(p); }

abstract resource credit();
resource ticket(n: int32) { owns n of credit(); }

int32 next(int32 n, int32 amount) {
    requires amount > 0;
    consumes amount of ticket(n);
    produces amount of ticket(result);
}

int32 caller(int32 n, int32 amount) {
    requires amount > 0;
    consumes amount of ticket(n);
    produces amount of ticket(result);
    ensures result >= 0;
}
```

```expect
pass
```
