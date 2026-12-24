# A global written by another file is read again after the call

The accepted twin of `a_global_declared_const_in_another_file_is_refused.md`:
both files declare the object without `const`.

```c filename=a_global_written_by_another_file_is_read_again_data.c
int value = 1;
void set(void) { value = 2; }
```

```c filename=a_global_written_by_another_file_is_read_again_main.c
extern int value;
void set(void);
int run(void) {
    int before = value;
    set();
    return before == value;
}
```

```click
verifying "a_global_written_by_another_file_is_read_again_data.c";
verifying "a_global_written_by_another_file_is_read_again_main.c";

void set() { owns value; ensures value == 2; }
int run() { owns value; requires value == 1; ensures result == 0; }
```

```expect
pass
```
