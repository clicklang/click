# A C++ source is not read as C

`sizeof('a')` is 4 in C and 1 in C++. Without a capture, Click would read this
file as C and prove the wrong value.

```c filename=t.cpp
int f() { return sizeof('a'); }
```

```click
verifying "t.cpp";
int32 f() {
    ensures result == 4;
}
```

```expect
fail: Click reads C++ only from a capture
```
