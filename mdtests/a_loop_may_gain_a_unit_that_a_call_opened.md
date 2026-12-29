# A loop may gain a unit that a call opened

`eat()` opens the units it takes one from. Each pass still ends with one more.

```c filename=a_loop_may_gain_a_unit_that_a_call_opened.c
void get(void);
void get2(void);
void eat(void);
void g(int n) {
    while (n > 0) {
        get2();
        eat();
        n = n - 1;
    }
}
```

```click
verifying "a_loop_may_gain_a_unit_that_a_call_opened.c";
abstract resource t(k: int32);
resource w(k: int32) { owns t(k); }
extern void get() { produces w(0); }
extern void get2() { produces 2 of w(0); }
extern void eat() { consumes w(0); }
void g(int32 n) {
    requires n >= 0;
    owns 4 of w(0);
} by {
    loop {
        decreases n;
        invariant n >= 0;
        owns 4 of w(0);
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
