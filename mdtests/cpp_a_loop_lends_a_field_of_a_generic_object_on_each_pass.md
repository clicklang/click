# A loop lends a field of a generic object on each pass

`lend` gives `this->value` back, so each pass ends holding the whole object
again. After `sink` takes the field for good, the second loop starts and ends
each pass with the object without it.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    T value;
    T other;
    void lend() noexcept { return; }
    void lend_other() noexcept { return; }
    void sink() noexcept { return; }
    void lend_all(int n) noexcept {
        int i = 0;
        while (i < n) {
            lend();
            i = i + 1;
        }
        sink();
        while (i > 0) {
            lend_other();
            i = i - 1;
        }
    }
};

int use(Box<int>& b) noexcept {
    b.lend_all(2);
    return 1;
}
```

```click
verifying "box.cpp";

template<class T> void Box<T>::lend() {
    owns this->value;
}

template<class T> void Box<T>::lend_other() {
    owns this->other;
}

template<class T> void Box<T>::sink() {
    consumes this->value;
}

template<class T> void Box<T>::lend_all(int n) {
    consumes *this;
    produces this->other;
    requires 0 <= n and n <= 5;
} by {
    step();
    loop {
        owns *this;
        invariant 0 <= i and i <= n;
        decreases n - i;
    }
    step();
    loop {
        invariant 0 <= i and i <= n;
        decreases i;
    }
    step_until(function.exit);
    close();
}

int32 use(Box<int>& b) {
    consumes b;
    produces b.other;
    ensures result == 1;
}
```

```expect
pass
```
