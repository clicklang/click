# loop_sorted_range_invariant unfolds a predicate invariant

Initialization introduces the two written indices and their range constraint,
then instantiates the existing sortedness fact. No viewability guard is added
by reading the array in the proposition.

```c filename=loop_sorted_range_invariant.c
int32 loop_sorted_range_invariant(int32 p[3]) {
    int32 i;
    i = 0;
    while (i < 3) {
        i = i + 1;
    }
    return i;
}
```

```click
verifying "loop_sorted_range_invariant.c";

predicate sorted(p: int32[], n: int32) {
    sorted_range(p, 0, n)
}

predicate sorted_range(p: int32[], lo: int32, hi: int32) {
    forall (i: int32) {
        forall (j: int32) {
            0 <= i and 0 <= j and lo <= i and i < j and j < hi implies p[i] <= p[j]
        }
    }
}

predicate all_le_range(p: int32[], lo: int32, hi: int32, x: int32) {
    forall (k: int32) {
        0 <= k and lo <= k and k < hi implies p[k] <= x
    }
}

int32 loop_sorted_range_invariant(int32 p[3]) {
    requires viewable(p[0..3]);
    requires sorted(p, 3);
    ensures still_sorted: sorted(p, 3);
} by {
    reveal(sorted(p, 3));
    reveal(sorted_range(p, 0, 3));
    step();
    step();
    loop carry_sorted {
        decreases 3 - i;
        invariant i >= 0 and i <= 3;
        invariant sorted(old(p), 3);

        initialize by {
            reveal(sorted(old(p), 3));
            reveal(sorted_range(p, 0, 3));
            have i >= 0 and i <= 3 by {
                all { i >= 0 => { close(); } i <= 3 => { close(); } }
            }
            have sorted(old(p), 3) by {
                reveal(sorted(old(p), 3));
                reveal(sorted_range(old(p), 0, 3));
                have forall (i: int32, j: int32) { 0 <= i and 0 <= j and 0 <= i and i < j and j < 3 implies old(p)[i] <= old(p)[j] } by {
                    intro() {
                        intro() {
                            intro() {
                                instantiate(forall (i: int32) {
                                    forall (j: int32) {
                                        0 <= i and 0 <= j and 0 <= i and i < j and j < 3 implies p[i] <= p[j]
                                    }
                                }, i);
                                instantiate(forall (j: int32) {
                                    0 <= i and 0 <= j and 0 <= i and i < j and j < 3 implies p[i] <= p[j]
                                }, j);
                                close();
                            }
                        }
                    }
                }
                close();
            }
        }
        maintain by {
            reveal(sorted(old(p), 3));
            reveal(sorted_range(p, 0, 3));
        }
    }
    step();
    reveal(sorted(old(p), 3));
    reveal(sorted_range(p, 0, 3));
    close();
}
```

```expect
pass
```
