# a typedef may not give a library type name another type

Click reads `bool` as its library type everywhere, so a source that gives the
name another type is refused: here the function returns 2, not 1.

```c filename=c_typedef_of_a_library_type_name_rejected.c
typedef char bool;

int f(void) {
    bool b = 2;
    return b;
}
```

```click
verifying "c_typedef_of_a_library_type_name_rejected.c";

int f() { ensures result == 1; }
```

```expect
fail: typedef `bool` gives a library type name another type
```
