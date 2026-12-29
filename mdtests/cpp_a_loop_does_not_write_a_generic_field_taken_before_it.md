# A loop does not write a generic field taken before it

The rest of the object is written at the loop, and `first` is not. An object
with a field missing starts and ends where the whole object does.

```cpp filename=pair.cpp function=use profile=normal_only templates=Pair<T>
template<class T> struct Pair {
    T first;
    T second;

    void take() noexcept { return; }
    void whole() noexcept { return; }

    void run(int n, T v) noexcept {
        take();
        int i = 0;
        while (i < n) { i = i + 1; }
        whole();
    }
};

int use(Pair<int>& p) noexcept { p.run(2, 1); return 1; }
```

```click
verifying "pair.cpp";

template<class T> void Pair<T>::take() { consumes this->first; produces uninitialized(this->first); }
template<class T> void Pair<T>::whole() { owns *this; }
template<class T> void Pair<T>::run(int n, T v) {
    owns *this;
    requires 0 <= n and n <= 5;
} by {
    step();
    step();
    loop {
        owns this->first;
        invariant 0 <= i and i <= n;
        decreases n - i;
    }
    step_until(function.exit);
    close();
}
int32 use(Pair<int>& p) { owns p; ensures result == 1; }
```

```expect
fail: holds its range as initialized, but the caller has not initialized every byte of it
```
