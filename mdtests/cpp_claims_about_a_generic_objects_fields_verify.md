# Claims about a generic object's fields verify

`Box<T>`'s field `value` has the template's parameter as its type, so `one`,
after it, has no byte offset Click knows. Click used to crash on these
contracts, when it wrote out a fact about the object. `set` leaves the last
element of `counts` as it was, and `poke`, which writes `a` through `p`, leaves `b`.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    int a;
    int b;
    int counts[3];
    T value;
    int* one;
    void set(T v) noexcept {
        value = v;
        return;
    }
    void poke(int* p, int i, T v) noexcept {
        value = v;
        p[i] = 7;
        return;
    }
};

int use(Box<int>& x, int* p) noexcept {
    x.set(1);
    x.poke(p, 0, 2);
    return 1;
}
```

```click
verifying "box.cpp";

template<class T> void Box<T>::set(T v) {
    owns *this;
    ensures this->counts[2] == old(this->counts[2]);
    ensures this->value == v;
} by {
    step_until(function.exit);
    close();
}

template<class T> void Box<T>::poke(int* p, int32 i, T v) {
    owns this->a;
    owns this->b;
    owns this->value;
    owns this->one;
    requires 0 <= i and i < 1;
    requires p == &this->a;
    ensures this->b == old(this->b);
} by {
    step_until(function.exit);
    close();
}
```

```expect
pass
```
