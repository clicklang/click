# an object hides a type name of the same spelling

C keeps typedef names, objects, functions and enumeration constants in one name
space, so `(T) + 1` adds to the variable `T` where one is visible and casts
`+1` where the typedef is.

```c filename=c_object_hides_a_type_name.c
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
verifying "c_object_hides_a_type_name.c";

int hidden_typedef() { ensures result == 4; }
int hidden_library_name() { ensures result == 2; }
int hidden_by_enumerator() { ensures result == 6; }
int visible_typedef() { ensures result == 1; }
```

```expect
pass
```
