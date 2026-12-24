# The difference of two struct pointers is not a pointer minus an integer

`p - q` is a distance in elements, a `long`. Stepping a struct pointer by an
integer is written in bytes, scaled by the struct's size, and the front end
scaled `q` too, as if it were that integer. With a null `q` that left `p`
itself, so `f` was proved to return 1. The subtraction is undefined in C, and
compiled programs return 0. Distances between struct pointers are not modeled,
so the subtraction is refused.

```c filename=struct_pointer_difference.c
struct s { int a; int b; };

int f(void) {
    struct s t[3];
    struct s *q = 0;
    struct s *p = t;
    return (long)(p - q) == (long)p;
}
```

```click
verifying "struct_pointer_difference.c";

int32 f() { ensures result == 1; }
```

```expect
fail: pointer operation has no known pointee type
```
