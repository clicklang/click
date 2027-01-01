# A returned count can be stored in a named child

`keep` promises no equality between the old and new values of `amount`.
Owning the outer resource gives the caller a bound on the returned field.

```c filename=transfer.c
void keep(int *p) { }
void caller(int *p) { keep(p); }
```

```click
verifying "transfer.c";
resource cell(p: int32*) { owns *p; }
resource bag(p: int32*) {
    field amount: int32;
    owns amount of cell(p);
}

resource outer(p: int32*) { owns b: bag(p); }

void keep(int32* p) {
    owns b: outer(p);
}

void caller(int32* p) {
    owns s: outer(p);
    ensures s.b.amount >= 0;
} by {
    step(keep, { b: s });
    have s.b.amount >= 0;
    step();
    close();
}
```

```expect
pass
```
