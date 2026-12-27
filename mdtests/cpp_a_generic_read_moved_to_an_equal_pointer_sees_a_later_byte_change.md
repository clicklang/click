# A generic read moved to an equal pointer sees a later byte change

`raw` is the address of `v`, and the write to `raw[8]` changes a byte of `v`,
here at least nine bytes long. Rewriting `v` to a read through `raw` picked
the state it reads in from its first eight bytes alone, which the write misses.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    T value;
    T other;
    void run(T& v, unsigned char* raw) noexcept {
        raw[8] = 7;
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
    requires sizeof(T) >= 9u64;
    requires raw == (&v as (uint8*));
    owns v;
    ensures v == old(v);
} by {
    step_until(function.exit);
}
```

```expect
fail: `ensures v == old(v)` failed
```
