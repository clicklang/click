# A package in a list keeps its own type at every depth

```click
function head(a: List<any>, fallback: any) -> any {
    match a {
        List::Nil => fallback,
        List::Cons(h, rest) => h,
    }
}
theorem nested(x: int32, v: any) {
    ensures head(List<any>::Cons(pack(x), List<any>::Nil), v) == pack(x) by {
        reveal(head(List<any>::Cons(pack(x), List<any>::Nil), v));
        close();
    }
}
```

```expect
pass
```
