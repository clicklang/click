# A generic field taken after a loop is not written

The loop finds the whole object written. `take` then leaves `first` unwritten,
so `whole`, which needs all of the object, is refused.

```cpp filename=pair.cpp function=use profile=normal_only templates=Pair<T>
template<class T> struct Pair {
    T first;
    T second;

    void take() noexcept { return; }
    void whole() noexcept { return; }

    void run(int n, T v) noexcept {
        int i = 0;
        while (i < n) { i = i + 1; }
        take();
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
    loop {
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
