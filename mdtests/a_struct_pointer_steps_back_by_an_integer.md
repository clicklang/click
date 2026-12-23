# A struct pointer steps back by an integer

The control for `a_struct_pointer_difference_is_not_an_integer_offset.md`: `p - n`,
`p -= n` and `p--` step by whole structs, for each integer type of `n`.

```c filename=struct_pointer_steps.c
struct s { int a; int b; };

int f(void) {
    struct s t[5];
    struct s *p = t + 4;
    unsigned char one = 1;
    long two = 2;
    t[0].b = 5;
    t[1].b = 6;
    t[3].b = 7;
    p = p - one;
    int r = p->b;
    p -= two;
    r = r * 10 + p->b;
    p--;
    return r * 10 + p->b;
}
```

```click
verifying "struct_pointer_steps.c";

int32 f() { ensures result == 765; }
```

```expect
pass
```
