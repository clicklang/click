# Overlapping alternatives in a return block

Finishing the middle arm does not exclude zero from either surviving arm.
```c filename=overlap.c
int id(int x) { return x; }
```

```click
verifying "overlap.c";
int32 id(int32 x) {
    requires x <= 0 or x == 0 or x >= 0;
    ensures result == x;
} by {
    step();
    cases ensuring { fact result == x; } {
        x <= 0 => { have result == x; },
        x == 0 => { finish(); close(); },
        x >= 0 => { have result == x; }
    }
    have x != 0;
    close();
}
```

```expect
fail: could not establish `x != 0`
```
