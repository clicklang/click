# A false claim about a generic object's fields is refused

`set` stores only `value`, so `a` keeps its own value, not `b`'s. `one` follows
`value`, whose type is the template's parameter, so its byte offset is unknown.
Click used to crash while reporting this failure.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    int a;
    int b;
    T value;
    int* one;
    void set(T v) noexcept {
        value = v;
        return;
    }
};

int use(Box<int>& x) noexcept {
    x.set(1);
    return 1;
}
```

```click
verifying "box.cpp";

template<class T> void Box<T>::set(T v) {
    owns *this;
    ensures this->a == old(this->b);
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: this->a == old(this->b)
```
