# A generic read moved to an equal pointer keeps its value

`raw` is the address of `v`, and the function writes only its own local. The
rewritten read of the whole `T` is still the read made at entry.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    T value;
    T other;
    void run(T& v, unsigned char* raw) noexcept {
        int n = 1;
        n = 2;
        return;
    }
};

int use(Box<int>& b, int& v, unsigned char* raw) noexcept {
    b.run(v, raw);
    return 1;
}
```

```click
verifying "box.cpp";

template<class T> void Box<T>::run(T& v, unsigned char* raw) {
    requires raw == (&v as (uint8*));
    owns v;
    ensures v == old(v);
} by {
    step_until(function.exit);
    have v == old(v) by {
        rewrite((&v as (uint8*)), raw);
        close();
    }
}
```

```expect
pass
```
