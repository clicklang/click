# A separation of a matched resource does not outlive a length it views

The child in the `match` arm reads its length from `*n`, which it only views.
Growing `*n` puts `d[1]`, here `*slot`, in what the resource covers.

```c filename=a_separation_of_a_matched_resource_does_not_outlive_a_length_it_views.c
void f(int *n, int *d, int *slot) { *n = 2; }
```

```click
verifying "a_separation_of_a_matched_resource_does_not_outlive_a_length_it_views.c";

spec enum Shape {
    Empty,
    Full(int32),
}

resource part(n: int32*, d: int32*) {
    field tag: int32;
    views *n;
    owns d[0..*n];
}

resource holder(n: int32*, d: int32*) {
    field shape: Shape;
    match shape {
        Shape::Empty => {
        },
        Shape::Full(x) => {
            owns c: part(n, d);
            fact c.tag == x;
        },
    }
}

void f(int32* n, int32* d, int32* slot) {
    owns t: holder(n, d);
    owns *n;
    requires *n == 1;
    requires separate(t, memory(*slot));
} by {
    step();
    have separate(t, memory(*slot)) by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `separate(t, memory(slot[0..1]))`
```
