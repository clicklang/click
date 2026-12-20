# One adaptation works on either endpoint of a grouped requirement

```click
predicate inside(x: int32) { 0 <= x and x <= 10 }
predicate high(x: int32) { x >= 12 }

theorem interval(x: int32) {
    requires 0 <= x and x <= 10;
    ensures inside(x) by { reveal(inside(x)); close(); }
}

theorem use_interval(x: int32, y: int32, z: int32) {
    requires 0 <= x;
    requires x <= 7;
    requires y >= 2 and y <= 10;
    requires 0 <= z and z < 10;
    ensures inside(x) by { deduce(0 <= x, x <= 7); }
    ensures inside(y) by { deduce(y >= 2 and y <= 10); }
    ensures inside(z) by {
        have h: 0 <= z and z < 10;
        deduce(h);
    }
}

theorem lower(x: int32) {
    requires high(x);
    ensures 12 <= x by { reveal(high(x)); close(); }
}

theorem weaker(x: int32) {
    requires high(x);
    ensures x >= 10 by { deduce(high(x)); }
}
```

```expect
pass
```
