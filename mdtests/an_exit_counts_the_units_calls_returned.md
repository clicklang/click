# An exit counts the units calls returned

Three units are held apart and one is open. The exit folds only that one.

```c filename=an_exit_counts_the_units_calls_returned.c
void get(void);
void get2(void);
void eat(void);
void g(void) {
    get(); get(); get();
}
```

```click
verifying "an_exit_counts_the_units_calls_returned.c";
abstract resource t(k: int32);
resource w(k: int32) { owns t(k); }
extern void get() { produces w(0); }
extern void get2() { produces 2 of w(0); }
extern void eat() { consumes w(0); }
void g() {
    consumes w(0);
    produces 4 of w(0);
} by {
    step_until(function.exit);
    unfold(w(0));
    close();
}
```

```expect
pass
```
