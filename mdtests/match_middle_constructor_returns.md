# A middle constructor reaches function exit before the others

```c filename=read.c
int read(int* p) { return 5; }
```

```click
verifying "read.c";

spec enum Tri { Zero, One, Other(int) }

resource cell(p: int*) {
    field model: Tri;
    match model {
        Tri::Zero => { owns p[0..1]; fact p[0] == 0; },
        Tri::One => { owns p[0..1]; fact p[0] == 1; },
        Tri::Other(value) => { owns p[0..1]; fact p[0] == value; },
    }
}

int read(int* p) {
    owns c: cell(p);
    ensures result == 5;
} by {
    match c.model {
        Tri::Zero => { have 1 == 1; },
        Tri::One => { step(); close(); },
        Tri::Other(value) => { have 1 == 1; },
    }
    step();
    close();
}
```

```expect
pass
```
