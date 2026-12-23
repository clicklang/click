# a hidden typedef name is not a cast

The false twin of `c_object_hides_a_type_name.md`: 1 is the value of the cast
of `+1` to the hidden type.

```c filename=c_object_hides_a_type_name_rejected.c
typedef int T;
enum { uint8_t = 5 };

int hidden_typedef(void) {
    int T = 3;
    return (T) + 1;
}

int hidden_library_name(void) {
    int size_t = 3;
    return (size_t) - 1;
}

int hidden_by_enumerator(void) { return (uint8_t) + 1; }

int visible_typedef(void) { return (T) + 1; }
```

```click
verifying "c_object_hides_a_type_name_rejected.c";

int hidden_typedef() { ensures result == 1; }
int hidden_library_name() { ensures result == 2; }
int hidden_by_enumerator() { ensures result == 6; }
int visible_typedef() { ensures result == 1; }
```

```expect
fail: 4 == 1
```
