# A range up to `sizeof(T)` does not grow at an instance

Read as bytes, `p[0u64..sizeof(T)]` is the one value `at` takes. `use` reads
the same clause at `int`, where it is four of them.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    T value;
    void at(T* p, T* q) noexcept { return; }
};

int use(Box<int>& b, int* p) noexcept {
    b.at(p, p);
    return 1;
}
```

```click
verifying "box.cpp";

template<class T> void Box<T>::at(T* p, T* q) {
    requires p == q;
    consumes *q;
    produces p[0u64..sizeof(T)];
}

int use(Box<int>& b, int* p) {
    consumes p[0..1];
    produces p[0..4];
    ensures result == 1;
}
```

```expect
fail: counts bytes, but its base does not point to bytes
```
