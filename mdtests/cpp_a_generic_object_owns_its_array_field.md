# A generic object owns its array field

`owns *this;` on a class template holds each element of an array field, here
`counts`, as it does on an ordinary class. A store to `value`, whose type is the
template's parameter, leaves the elements as they were. Click used to stop with
an internal error on this contract.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    int counts[2];
    T value;
    void set(T& v) noexcept {
        value = v;
        return;
    }
};

int use(Box<int>& b, int& v) noexcept {
    b.set(v);
    return 1;
}
```

```click
verifying "box.cpp";

template<class T> void Box<T>::set(T& v) {
    owns *this;
    owns v;
    ensures this->counts[0] == old(this->counts[0]);
    ensures this->counts[1] == old(this->counts[1]);
} by {
    step_until(function.exit);
    close();
}
```

```expect
pass
```
