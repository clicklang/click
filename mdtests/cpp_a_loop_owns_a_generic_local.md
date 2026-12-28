# A loop owns a generic local by its name

`held` has no size that is one number; the clause owns the whole object, as
`*p` does for a pointer.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    T value;
    T other;
    void hold(int n) noexcept {
        Box<T> held{value, other};
        int i = 0;
        while (i < n) {
            i = i + 1;
        }
    }
};

int use(Box<int>& b) noexcept {
    b.hold(2);
    return 1;
}
```

```click
verifying "box.cpp";

template<class T> void Box<T>::hold(int n) {
    views *this;
    requires 0 <= n and n <= 5;
} by {
    step();
    step();
    step();
    step();
    loop {
        owns held;
        invariant 0 <= i and i <= n;
        decreases n - i;
    }
    step_until(function.exit);
    close();
}

int32 use(Box<int>& b) {
    views b;
    ensures result == 1;
}
```

```expect
pass
```
