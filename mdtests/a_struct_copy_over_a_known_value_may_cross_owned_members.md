# A struct copy over a known value may cross two owned members

`owns g2.tag` and `owns g2.payload.number` together hold all of `g2`, so the
assignment is inside the footprint though neither clause covers it alone.

```c filename=a.c
union payload {
    int32 number;
    int32* pointer;
};

struct packet {
    int32 tag;
    union payload payload;
};

struct packet g;
struct packet g2;
int32 other[4];

int32 loop_writes_other() {
    int32 i;
    g2.tag = 5;
    g2 = g;
    i = 0;
    while (i < 4) {
        other[i] = 0;
        i = i + 1;
    }
    return g2.payload.number;
}
```

```click
verifying "a.c";

int32 loop_writes_other() {
    owns g.tag;
    owns g.payload.number;
    owns g2.tag;
    owns g2.payload.number;
    owns other[0..4];
    requires g.payload.number == 3;
    ensures result == 3;
} by {
    step();
    step();
    step();
    step();
    loop {
        owns other[0..4];
        decreases 4 - i;
        invariant i >= 0;
        invariant i <= 4;
    }
}
```

```expect
pass
```
