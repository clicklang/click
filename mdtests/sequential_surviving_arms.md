# Sequential surviving arms

Each split leaves one continuing frontier. These siblings exceed the
nesting limit if a survivor starts a nested proof for the whole suffix.
The two final matches exercise the same handoff without stepping C on
the surviving arms.

```c filename=f.c
int f(int x) {
    if (x == 0) return 0;
    if (x == 1) return 1;
    switch (x) { case 2: return 2; }
    if (x == 3) return 3;
    if (x == 4) return 4;
    if (x == 5) return 5;
    if (x == 6) return 6;
    if (x == 7) return 7;
    switch (x) { case 8: return 8; }
    if (x == 9) return 9;
    if (x == 10) return 10;
    if (x == 11) return 11;
    return x;
}
```

```click
verifying "f.c";
spec enum Tag { Left, Right }
resource token(i: int32) { field tag: Tag; }
int32 f(int32 x) {
    requires x == 4 or x < 4 or x > 4;
    requires x == 10 or x < 10 or x > 10;
    owns c12: token(12);
    owns c13: token(13);
    ensures result == x;
} by {
    branch { true => { step(); } false => {} }
    if x == 1 { step(); step(); } else { step(); step(); }
    branch { 2 => { step(); } default => {} }
    cases { x == 3 => { step(); step(); } x != 3 => { step(); step(); } }
    cases { x == 4 => { step(); step(); } x < 4 => { step(); step(); } x > 4 => { step(); step(); } }
    branch { true => { step(); } false => {} }
    branch { true => { step(); } false => {} }
    if x == 7 { step(); step(); } else { step(); step(); }
    branch { 8 => { step(); } default => {} }
    cases { x == 9 => { step(); step(); } x != 9 => { step(); step(); } }
    cases { x == 10 => { step(); step(); } x < 10 => { step(); step(); } x > 10 => { step(); step(); } }
    branch { true => { step(); } false => {} }
    match c12.tag { Tag::Left => { step_until(function.exit); }, Tag::Right => {}, }
    match c13.tag { Tag::Left => { step_until(function.exit); }, Tag::Right => {}, }
    step();
    close();
}
```

```expect
pass
```
