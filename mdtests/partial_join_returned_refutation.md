# Two constructors rejoin after another opens a resource to prove false

```c filename=id.c
int32 id(int32 x) { return x; }
```

```click
verifying "id.c";

spec enum Tag { A, B, C }
resource tag() { field model: Tag; }
resource non_a() {
    field model: Tag;
    fact model != Tag::A;
}
int32 id(int32 x) {
    owns r: tag();
    owns n: non_a();
    requires r.model == n.model;
    ensures result == x;
    ensures n.model == old(n.model);
} by {
    step_until(function.exit);
    match r.model ensuring { fact result == x; } {
        Tag::A => {
            unfold(n);
            have false by close();
            close();
        },
        Tag::B => { have r.model != Tag::A; },
        Tag::C => { have r.model != Tag::A; },
    }
    have r.model != Tag::A;
    close();
}
```

```expect
pass
```
