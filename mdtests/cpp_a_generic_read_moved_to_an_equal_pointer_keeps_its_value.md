# A generic read moved to an equal pointer keeps its value

`raw` is the address of `v`, and the write goes to a byte owned apart from it.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    T value;
    T other;
    void run(T& v, unsigned char* raw, unsigned char* out) noexcept {
        out[0] = 7;
        return;
    }
};

int use(Box<int>& b, int& v, unsigned char* raw, unsigned char* out) noexcept {
    b.run(v, raw, out);
    return 1;
}
```

```click
verifying "box.cpp";

template<class T> void Box<T>::run(T& v, unsigned char* raw, unsigned char* out) {
    requires raw == (&v as (uint8*));
    owns v;
    owns out[0..1];
    ensures v == old(v);
}
```

```expect
pass
```
