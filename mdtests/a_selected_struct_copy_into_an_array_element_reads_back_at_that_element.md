# A selected struct copied into `a[i]` reads back at `a[1]`

The true control of
`a_selected_struct_copy_into_an_array_element_changes_an_aliased_element.md`.

```c filename=copy.c
struct s { int x; int y; };
int f(int c, int i) {
    struct s v; struct s w; struct s a[2];
    v.x=1;v.y=1;w.x=2;w.y=2;
    a[0].x=1; a[0].y=1; a[1].x=1; a[1].y=1;
    struct s *p = a;
    p = p + i;
    *p = c ? v : w;
    return a[1].x;
}
```

```click
verifying "copy.c";

int32 f(int32 c, int32 i) {
    requires c == 0;
    requires i == 1;
    ensures result == 2;
}
```

```expect
pass
```
