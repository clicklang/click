# A borrower needs a live member even when the body is empty

A call which returns its input cannot provide the first unit of a population.
The same ownership check applies when the call is suspended until a join.

```c filename=borrow.c
void borrow(void *p) {}
void use(void *p) { borrow(p); }
```

```click
verifying "borrow.c";
authorized resource unit(p: void*) {}
void borrow(void* p) { owns unit(p); }
void use(void* p) {
    produces unit(p);
} by {
    step(borrow);
    step_until(function.exit);
    close();
}
```

```expect
fail: missing resource fact `owns unit(p)`
```
