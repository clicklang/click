# bubble_sort3_loop preserves the three-cell permutation

This checks that the loop-shaped fixed-size bubble sort preserves the
standard-library permutation predicate over the entry-state cells.
Each swap path compares the count in its final cell order with the count
in the original order.

```c filename=bubble_sort3_loop_permutation.c
int32 bubble_sort3_loop_permutation(int32 p[3]) {
    int32 i;
    int32 j;
    int32 tmp;
    i = 0;
    while (i < 3) {
        j = 0;
        while (j < 2) {
            if (p[j + 1] < p[j]) {
                tmp = p[j];
                p[j] = p[j + 1];
                p[j + 1] = tmp;
            }
            j = j + 1;
        }
        i = i + 1;
    }
    return 0;
}
```

```click
import click::permutation;

verifying "bubble_sort3_loop_permutation.c";

int32 bubble_sort3_loop_permutation(int32 p[3]) {
    consumes p[0..3];
    ensures permutation: permutation::permutation(p, old(p), 0, 3) by {
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        if p[(j + 1)] < p[j] {
            step();
            step();
            step();
            step();
            step();
            step();
            if p[(j + 1)] < p[j] {
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                if p[(j + 1)] < p[j] {
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    reveal(permutation::permutation(p, old(p), 0, 3));
                    have forall (x: int32) { permutation::count(p, 0, 3, x) == permutation::count(old(p), 0, 3, x) } by {
                        intro() {
                            reveal(permutation::count(p, 0, 3, x));
                            reveal(permutation::count(old(p), 0, 3, x));

                            have to_integer(
                                0 + (if old(p[2]) == x { 1 } else { 0 })
                                  + (if old(p[1]) == x { 1 } else { 0 })
                                  + (if old(p[0]) == x { 1 } else { 0 })
                            ) == to_integer(
                                0 + (if old(p[0]) == x { 1 } else { 0 })
                                  + (if old(p[1]) == x { 1 } else { 0 })
                                  + (if old(p[2]) == x { 1 } else { 0 })
                            ) by { close(); }
                            close();
                        }
                    }
                    close();
                } else {
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    reveal(permutation::permutation(p, old(p), 0, 3));
                    have forall (x: int32) { permutation::count(p, 0, 3, x) == permutation::count(old(p), 0, 3, x) } by {
                        intro() {
                            reveal(permutation::count(p, 0, 3, x));
                            reveal(permutation::count(old(p), 0, 3, x));

                            have to_integer(
                                0 + (if old(p[1]) == x { 1 } else { 0 })
                                  + (if old(p[2]) == x { 1 } else { 0 })
                                  + (if old(p[0]) == x { 1 } else { 0 })
                            ) == to_integer(
                                0 + (if old(p[0]) == x { 1 } else { 0 })
                                  + (if old(p[1]) == x { 1 } else { 0 })
                                  + (if old(p[2]) == x { 1 } else { 0 })
                            ) by { close(); }
                            close();
                        }
                    }
                    close();
                }
            } else {
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                reveal(permutation::permutation(p, old(p), 0, 3));
                have forall (x: int32) { permutation::count(p, 0, 3, x) == permutation::count(old(p), 0, 3, x) } by {
                    intro() {
                        reveal(permutation::count(p, 0, 3, x));
                        reveal(permutation::count(old(p), 0, 3, x));

                        have to_integer(
                            0 + (if old(p[1]) == x { 1 } else { 0 })
                              + (if old(p[0]) == x { 1 } else { 0 })
                              + (if old(p[2]) == x { 1 } else { 0 })
                        ) == to_integer(
                            0 + (if old(p[0]) == x { 1 } else { 0 })
                              + (if old(p[1]) == x { 1 } else { 0 })
                              + (if old(p[2]) == x { 1 } else { 0 })
                        ) by { close(); }
                        close();
                    }
                }
                close();
            }
        } else {
            step();
            step();
            step();
            step();
            if p[(j + 1)] < p[j] {
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                if p[(j + 1)] < p[j] {
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    reveal(permutation::permutation(p, old(p), 0, 3));
                    have forall (x: int32) { permutation::count(p, 0, 3, x) == permutation::count(old(p), 0, 3, x) } by {
                        intro() {
                            reveal(permutation::count(p, 0, 3, x));
                            reveal(permutation::count(old(p), 0, 3, x));

                            have to_integer(
                                0 + (if old(p[2]) == x { 1 } else { 0 })
                                  + (if old(p[0]) == x { 1 } else { 0 })
                                  + (if old(p[1]) == x { 1 } else { 0 })
                            ) == to_integer(
                                0 + (if old(p[0]) == x { 1 } else { 0 })
                                  + (if old(p[1]) == x { 1 } else { 0 })
                                  + (if old(p[2]) == x { 1 } else { 0 })
                            ) by { close(); }
                            close();
                        }
                    }
                    close();
                } else {
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    reveal(permutation::permutation(p, old(p), 0, 3));
                    have forall (x: int32) { permutation::count(p, 0, 3, x) == permutation::count(old(p), 0, 3, x) } by {
                        intro() {
                            reveal(permutation::count(p, 0, 3, x));
                            reveal(permutation::count(old(p), 0, 3, x));

                            have to_integer(
                                0 + (if old(p[0]) == x { 1 } else { 0 })
                                  + (if old(p[2]) == x { 1 } else { 0 })
                                  + (if old(p[1]) == x { 1 } else { 0 })
                            ) == to_integer(
                                0 + (if old(p[0]) == x { 1 } else { 0 })
                                  + (if old(p[1]) == x { 1 } else { 0 })
                                  + (if old(p[2]) == x { 1 } else { 0 })
                            ) by { close(); }
                            close();
                        }
                    }
                    close();
                }
            } else {
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                step();
                reveal(permutation::permutation(p, old(p), 0, 3));
                have forall (x: int32) { permutation::count(p, 0, 3, x) == permutation::count(old(p), 0, 3, x) } by {
                    intro() {
                        reveal(permutation::count(p, 0, 3, x));
                        reveal(permutation::count(old(p), 0, 3, x));
                        close();
                    }
                }
                close();
            }
        }
    }
}
```

```expect
pass
```
