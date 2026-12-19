# Surviving arms share one resource scope

Each return leaves the proof. The live path keeps the body open across
all four splits, then restores the slot before the next `with`.

```c filename=survivors.c
int keep(int *p, int x) {
    if (x == 0) return 0;
    switch (x) { case 1: return 1; }
    if (x == 2) return 2;
    return x;
}
```

```click
verifying "survivors.c";

spec enum Tag { Left, Right }
resource slot(p: int32*) {
    field tag: Tag;
    owns p[0..1];
}

int32 keep(int32* p, int32 x) {
    requires x == 2 or x < 2 or x > 2;
    owns r: slot(p);
    ensures result == x;
} by {
    with(r) {
        branch { true => { step(); } false => {} }
        branch { 1 => { step(); } default => {} }
        cases {
            x == 2 => { step(); step(); }
            x < 2 => { step(); step(); }
            x > 2 => { step(); step(); }
        }
        match r.tag {
            Tag::Left => { step(); },
            Tag::Right => {},
        }
    }
    with(r) { have x != 0; }
    step();
}
```

```expect
pass
```
