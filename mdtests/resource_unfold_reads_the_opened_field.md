# A loop can read an opened resource field at its entry

The loop invariant reads the captured prefix at loop entry. The opening
keeps that value available while the proof advances through the loop and
refolds the resource.

```c filename=resource_unfold_reads_the_opened_field.c
int32 claim(int32* data, int32* occupied, int32 capacity) {
    int32 i;
    i = 0;
    while (occupied[i] == 1) {
        i = i + 1;
    }
    occupied[i] = 1;
    return i;
}
```

```click
resource claimed_prefix(data: int32*, occupied: int32*, capacity: int32) {
    field prefix: int32;
    owns occupied[0..capacity];
    owns data[prefix..capacity];
    fact 0 <= prefix;
    fact prefix <= capacity;
    fact forall (k: int32) {
        0 <= k and k < prefix implies occupied[k] == 1
    };
    fact forall (k: int32) {
        prefix <= k and k < capacity implies occupied[k] == 0
    };
}

verifying "resource_unfold_reads_the_opened_field.c";

int32 claim(int32* data, int32* occupied, int32 capacity) {
    consumes before: claimed_prefix(data, occupied, capacity);
    produces after: claimed_prefix(data, occupied, capacity);
    produces data[result..result + 1];
    requires before.prefix < capacity;
    ensures result == old(before.prefix);
    ensures after.prefix == result + 1;
} by {
    let { prefix: p } = unfold(before);
    step();
    step();
    loop {
        decreases p - i;
        invariant 0 <= i and i <= old(before.prefix);
        owns occupied[0..capacity];
        initialize by close();
        maintain by {
            let iteration = statement(2).statement(0).entry;
            have i < p by {
                if i < p {
                    close();
                } else {
                    have i == p;
                    have p <= i by {
                        rewrite(i, p);
                        close();
                    }
                    have i < capacity by {
                        rewrite(i, p);
                        close();
                    }
                    have occupied[i] == 0 by {
                        instantiate(forall (k: int32) {
                            p <= k and k < capacity implies occupied[k] == 0
                        }, i);
                        close();
                    }
                    have not (occupied[i] == 1) by {
                        rewrite(occupied[i], 0);
                        close();
                    }
                    close();
                }
            }
            have i + 1 <= p;
            have 0 <= i + 1;
            step();
            have 0 <= i and i <= p;
            have 0 <= p by close();
            have 0 <= 0 - at(iteration, i) + p - 1 by {
                deduce(
                    0 <= at(iteration, i),
                    at(iteration, i) < p,
                    0 <= p
                );
            }
            have 0 - at(iteration, i) + p - 1 < 0 - at(iteration, i) + p by {
                deduce(
                    0 <= at(iteration, i),
                    at(iteration, i) < p,
                    0 <= p
                );
            }
        }
    }
    have i == p by {
        if i < p {
            have occupied[i] == 1 by {
                instantiate(forall (k: int32) {
                    0 <= k and k < p implies occupied[k] == 1
                }, i);
                close();
            }
            close();
        } else {
            have i == p;
            close();
        }
    }
    step();
    have to_integer(p + 1) <= to_integer(capacity);
    have 0 <= to_integer(p + 1);
    have forall (k: int32) {
        0 <= k and to_integer(k) < to_integer(p + 1) implies occupied[k] == 1
    } by {
        intro() {
            intro() {
                have 0 <= k;
                have to_integer(k) < to_integer(p + 1);
                if k < p {
                    have at(statement(3).entry, occupied[k]) == 1 by {
                        have at(statement(3).entry, 0) <= at(statement(3).entry, k) and
                                at(statement(3).entry, k) < at(statement(3).entry, p);
                        instantiate(forall (j: int32) {
                            at(statement(3).entry, 0) <= at(statement(3).entry, j) and
                                at(statement(3).entry, j) < at(statement(3).entry, p) implies
                                at(statement(3).entry, occupied[j]) == at(statement(3).entry, 1)
                        }, k);
                        close();
                    }
                    have k != p;
                    have k != i by {
                        rewrite(i, p);
                        close();
                    }
                    have separate(memory(occupied[i]), memory(occupied[k])) by {
                        apply(click::separation::separate_elements(occupied, i, k));
                    }
                    have separate(statement(3).footprint, memory(occupied[k])) by {
                        deduce(separate(memory(occupied[i]), memory(occupied[k])));
                    }
                    have occupied[k] == at(statement(3).entry, occupied[k]) by {
                        preserve(memory(occupied[k]), statement(3));
                    }
                    close();
                } else {
                    have k <= p;
                    have k == p;
                    rewrite(k, p);
                    close();
                }
            }
        }
    }
    have forall (k: int32) {
        to_integer(p + 1) <= to_integer(k) and k < capacity implies occupied[k] == 0
    } by {
        intro() {
            intro() {
                have to_integer(p + 1) <= to_integer(k);
                have k < capacity;
                have p < p + 1;
                have p < k;
                have p <= k;
                have at(statement(3).entry, occupied[k]) == 0 by {
                    have at(statement(3).entry, p) <= at(statement(3).entry, k) and
                            at(statement(3).entry, k) < at(statement(3).entry, capacity);
                    instantiate(forall (j: int32) {
                        at(statement(3).entry, p) <= at(statement(3).entry, j) and
                            at(statement(3).entry, j) < at(statement(3).entry, capacity) implies
                            at(statement(3).entry, occupied[j]) == at(statement(3).entry, 0)
                    }, k);
                    close();
                }
                have i < k by {
                    rewrite(i, p);
                    close();
                }
                have i != k;
                have separate(memory(occupied[i]), memory(occupied[k])) by {
                    apply(click::separation::separate_elements(occupied, i, k));
                }
                have separate(statement(3).footprint, memory(occupied[k])) by {
                    deduce(separate(memory(occupied[i]), memory(occupied[k])));
                }
                have occupied[k] == at(statement(3).entry, occupied[k]) by {
                    preserve(memory(occupied[k]), statement(3));
                }
                close();
            }
        }
    }
    let after = fold(claimed_prefix(data, occupied, capacity), { prefix: p + 1 });
    step();
    close();
}
```

```expect
pass
```
