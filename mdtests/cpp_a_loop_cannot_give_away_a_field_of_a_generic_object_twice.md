# A loop cannot give away a field of a generic object twice

`sink` consumes `this->value`, so a pass ends holding the object without that
field, which is not the object the loop started with. If the two counted as
the same resource, each pass would give the field another owner.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    T value;
    T other;
    void sink() noexcept { return; }
    void sink_all(int n) noexcept {
        int i = 0;
        while (i < n) {
            sink();
            i = i + 1;
        }
    }
};

int use(Box<int>& b) noexcept {
    b.sink_all(2);
    return 1;
}
```

```click
verifying "box.cpp";

template<class T> void Box<T>::sink() {
    consumes this->value;
}

template<class T> void Box<T>::sink_all(int n) {
    owns *this;
    requires 0 <= n and n <= 5;
} by {
    step();
    loop {
        owns *this;
        invariant 0 <= i and i <= n;
        decreases n - i;
    }
    step_until(function.exit);
    close();
}

int32 use(Box<int>& b) {
    owns b;
    ensures result == 1;
}
```

```expect
fail: loop state join changes resource ownership
```
