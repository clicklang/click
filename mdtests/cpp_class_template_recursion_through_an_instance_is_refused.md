# A class template's method may not reach itself through another instance

`Cell<T>::spin` calls `Cell<int>::spin`, whose body is `Cell<T>::spin` again
at `int`, so no call returns. The instance has no body of its own; its call
is still recursion of the template's method.

```cpp filename=cell.cpp function=pick profile=normal_only templates=Cell<T>
template<class T> class Cell {
    T value;

public:
    int spin(Cell<int>& other) noexcept { return other.spin(other); }
};

int pick(Cell<long>& first, Cell<int>& second) noexcept {
    return first.spin(second);
}
```

```click
verifying "cell.cpp";

template<class T> int Cell<T>::spin(Cell<int>& other) {
    ensures 0 == 1;
}

int pick(Cell<long>& first, Cell<int>& second) {
    ensures 0 == 1;
}
```

```expect
fail: the call to `Cell<int>::spin` can execute a body that makes the same call again
```
