# A global declared `const` in another file is refused

The types of the two declarations are not compatible, so C leaves the program
undefined (C11 6.2.7p2). At `-O2`, GCC and Clang take `value` as unchanged by
the call and `run` returns 1.

```c filename=a_global_declared_const_in_another_file_is_refused_data.c
int value = 1;
void set(void) { value = 2; }
```

```c filename=a_global_declared_const_in_another_file_is_refused_main.c
extern const int value;
void set(void);
int run(void) {
    int before = value;
    set();
    return before == value;
}
```

```click
verifying "a_global_declared_const_in_another_file_is_refused_data.c";
verifying "a_global_declared_const_in_another_file_is_refused_main.c";

void set() { owns value; ensures value == 2; }
int run() { owns value; requires value == 1; ensures result == 0; }
```

```expect
fail: conflicting const qualifiers for global `value`
```
