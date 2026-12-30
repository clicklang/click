# A generic object's field kept across a call expands

`a` follows a field whose type is the template's parameter, so it has no byte
offset Click knows. The call's contract keeps `a`, and the store to `value`
does not reach it. The expansion names the cell `a` is read from by its written
field; it used to print an internal read that does not parse.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    T value;
    int a;
    void sink() noexcept { return; }
    void run(T v) noexcept {
        sink();
        value = v;
        return;
    }
};

int use(Box<int>& b) noexcept {
    b.run(1);
    return 1;
}
```

```click
verifying "box.cpp";

template<class T> extern void Box<T>::sink() {
    owns *this;
    ensures this->a == old(this->a);
}

template<class T> void Box<T>::run(T v) {
    owns *this;
    ensures this->a == old(this->a);
} by {
    step_until(function.exit);
    close();
}
```

```expect
pass
```
