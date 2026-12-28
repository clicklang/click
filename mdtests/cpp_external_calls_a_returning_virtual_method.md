# An override that returns may stand behind an external function's calls

`apply` may call `Derived::put` through its `Base&`, and `Derived::put` calls
an external function whose parameters reach no object with a virtual method.

```cpp filename=put.cpp function=use profile=normal_only
struct Log {
    int count;
};

struct Base {
    virtual int put(Log& log, int x) noexcept = 0;
};

int note(Log& log, int x) noexcept;
int apply(Base& base, Log& log, int x) noexcept;

struct Derived : Base {
    int put(Log& log, int x) noexcept override { return note(log, x); }
};

int use(Derived& derived, Log& log, int x) noexcept {
    return apply(derived, log, x) + derived.put(log, x);
}
```

```click
verifying "put.cpp";

extern int Base::put(Log& log, int x) {
    ensures result == 1;
}

extern int note(Log& log, int x) {
    ensures result == 1;
}

extern int apply(Base& base, Log& log, int x) {
    ensures result == 1;
}

int Derived::put(Log& log, int x) {
    ensures result == 1;
}

int use(Derived& derived, Log& log, int x) {
    ensures result == 2;
}
```

```expect
pass
```
