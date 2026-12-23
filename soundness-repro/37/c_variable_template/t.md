# case

```cpp filename=t.cpp function=caller profile=normal_only templates=Cell<T>
template<class T> inline constexpr long tag = 1;
template<> inline constexpr long tag<int> = 2;
template<class T> struct Cell { T value; long kind() const noexcept { return tag<T>; } };
long caller(const Cell<int>& c) noexcept { return c.kind(); }
```

```click
verifying "t.cpp";
template<class T> long Cell<T>::kind() const { ensures result == 1; }
long caller(const Cell<int>& c) { ensures result == 1; }
```

```expect
pass
```
