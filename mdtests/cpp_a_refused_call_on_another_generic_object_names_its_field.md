# A refused call on another generic object names its field

`run` gives away `o`'s first field through `sink` but promises all of `o` back.
The refusal names the field, whose offset depends on `T`.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    T value;
    T other;
    void sink() noexcept { return; }
    void run(Box<T>& o) noexcept { o.sink(); return; }
};

int use(Box<int>& b, Box<int>& c) noexcept { b.run(c); return 1; }
```

```click
verifying "box.cpp";

template<class T> void Box<T>::sink() {
    consumes this->value;
}

template<class T> void Box<T>::run(Box<T>& o) {
    owns *this;
    owns o;
}

int32 use(Box<int>& b, Box<int>& c) {
    owns b;
    owns c;
    ensures result == 1;
}
```

```expect
fail: missing resource fact `owns o->value
```
