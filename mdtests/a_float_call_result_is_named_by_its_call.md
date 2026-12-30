# A float call result is named by its call

Inside its statement the result is `statement(0).call(identity, 0).result`. A
later assignment to the local that held it leaves `statement(0).result`.

```c filename=t.c
double identity(double x) { return x; }
double negated(double x) { return -identity(x); }
double replaced(double x) {
    double y = identity(x);
    y = 1.0;
    return x;
}
float narrow(float x) { return x; }
float twice(float x) {
    float y = narrow(x);
    y = narrow(y);
    return y;
}
```

```click
verifying "t.c";

double identity(double x) { ensures result == x; }
float narrow(float x) { ensures result == x; }

double negated(double x) {
    ensures result == -x;
} by {
    step();
    have named: statement(0).call(identity, 0).result == x by close();
    step();
    close();
}

double replaced(double x) {
    ensures result == x;
}

float twice(float x) {
    ensures result == x;
}
```

```expect
pass
```
