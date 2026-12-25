# A global array declared `const` in another file is refused

As for a scalar, GCC and Clang take `value[0]` as unchanged by the call at
`-O2`, and `run` returns 1.

```c filename=a_global_array_declared_const_in_another_file_is_refused_data.c
int value[2] = {1, 1};
void set(void) { value[0] = 2; }
```

```c filename=a_global_array_declared_const_in_another_file_is_refused_main.c
extern const int value[2];
void set(void);
int run(void) {
    int before = value[0];
    set();
    return before == value[0];
}
```

```click
verifying "a_global_array_declared_const_in_another_file_is_refused_data.c";
verifying "a_global_array_declared_const_in_another_file_is_refused_main.c";

void set() { owns value[0..2]; ensures value[0] == 2; }
int run() { owns value[0..2]; requires value[0] == 1; ensures result == 0; }
```

```expect
fail: conflicting const qualifiers for global array `value`
```
