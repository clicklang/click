# An external function may call a virtual method of an object it is given

`apply` is declared only, so its body may be `return base.put(base, x);`.
`Derived::put` calls it with a `Base&`, and neither call would return.

```cpp filename=put.cpp function=use profile=normal_only
struct Base {
    virtual int put(Base& other, int x) noexcept = 0;
};

int apply(Base& base, int x) noexcept;

struct Derived : Base {
    int put(Base& other, int x) noexcept override { return apply(other, x); }
};

int use(Derived& derived, int x) noexcept {
    return derived.put(derived, x);
}
```

```click
verifying "put.cpp";

extern int Base::put(Base& other, int x) {
    ensures 0 == 1;
}

extern int apply(Base& base, int x) {
    ensures 0 == 1;
}

int Derived::put(Base& other, int x) {
    ensures 0 == 1;
}

int use(Derived& derived, int x) {
    ensures 0 == 1;
}
```

```expect
fail: the call to `apply` can execute a body that makes the same call again
```
