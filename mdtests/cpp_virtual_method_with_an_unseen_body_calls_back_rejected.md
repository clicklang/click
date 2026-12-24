# A virtual method with a body Click does not see can call back

`Base::put` is not pure: its body is in a source this proof does not verify.
That body may call `get` on `other`, which calls `put` again, so
`Derived::get` is not known to return. `Quiet` overrides `put`, but a call on a
`Derived` still runs the body of `Base::put`.

```cpp filename=put.cpp function=use;quiet profile=normal_only
struct Base {
    virtual int put(Base& other, int x) noexcept;
    virtual int get(Base& other, int x) noexcept = 0;
};

struct Derived : Base {
    int get(Base& other, int x) noexcept override { return other.put(other, x); }
};

struct Quiet : Base {
    int put(Base& other, int x) noexcept override { return 1; }
    int get(Base& other, int x) noexcept override { return 1; }
};

int use(Derived& derived, int x) noexcept {
    return derived.get(derived, x);
}

int quiet(Quiet& q, int x) noexcept {
    return q.put(q, x);
}
```

```click
verifying "put.cpp";

extern int Base::put(Base& other, int x) {
    ensures result == 1;
}

extern int Base::get(Base& other, int x) {
    ensures result == 1;
}

int Derived::get(Base& other, int x) {
    ensures result == 1;
}

int Quiet::put(Base& other, int x) {
    ensures result == 1;
}

int Quiet::get(Base& other, int x) {
    ensures result == 1;
}

int use(Derived& derived, int x) {
    ensures result == 1;
}

int quiet(Quiet& q, int x) {
    ensures result == 1;
}
```

```expect
fail: the call to `Base::put` can execute a body that makes the same call again
```
