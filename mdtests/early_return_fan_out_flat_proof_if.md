# An early-return fan-out written as sequential proof `if`s

`g` allocates a cell, returns `-1` if the allocation fails, frees it, and
then returns `a` from the first of twelve sequential `if (a == k) return k;`
tests that matches. The proof is the one `click expand` writes: each C test
is a proof `if` written after the previous one, whose `then` arm returns and
whose `else` arm takes the branch-entry steps and stops at the C `if`'s
join. The proof does not nest, so it verifies past the region depth at which
the nested spelling is refused
(`early_return_fan_out_nested_proof_if_bound_named.md`).

```c filename=fan_out.c
void *malloc(unsigned long size);
void free(void *ptr);

int g(int a) {
    int *p = malloc(sizeof(int));
    if (p == 0) {
        return -1;
    }
    *p = a;
    free(p);
    if (a == 0) {
        return 0;
    }
    if (a == 1) {
        return 1;
    }
    if (a == 2) {
        return 2;
    }
    if (a == 3) {
        return 3;
    }
    if (a == 4) {
        return 4;
    }
    if (a == 5) {
        return 5;
    }
    if (a == 6) {
        return 6;
    }
    if (a == 7) {
        return 7;
    }
    if (a == 8) {
        return 8;
    }
    if (a == 9) {
        return 9;
    }
    if (a == 10) {
        return 10;
    }
    if (a == 11) {
        return 11;
    }
    return -1;
}
```

```click
verifying "fan_out.c";

int g(int a) {
    ensures result == a or result == -1 by {
        step();
        step();
        if at(region(2).entry, p) == at(region(2).entry, 0) {
            step();
            step();
            have result == a or result == -1 by {
                close();
            }
            close();
        } else {
            step();
            step();
        }
        step();
        step();
        if at(region(7).entry, a) == at(region(7).entry, 0) {
            step();
            step();
            have result == a or result == -1 by {
                close();
            }
            close();
        } else {
            step();
            step();
        }
        if at(region(10).entry, a) == at(region(10).entry, 1) {
            step();
            step();
            have result == a or result == -1 by {
                close();
            }
            close();
        } else {
            step();
            step();
        }
        if at(region(13).entry, a) == at(region(13).entry, 2) {
            step();
            step();
            have result == a or result == -1 by {
                close();
            }
            close();
        } else {
            step();
            step();
        }
        if at(region(16).entry, a) == at(region(16).entry, 3) {
            step();
            step();
            have result == a or result == -1 by {
                close();
            }
            close();
        } else {
            step();
            step();
        }
        if at(region(19).entry, a) == at(region(19).entry, 4) {
            step();
            step();
            have result == a or result == -1 by {
                close();
            }
            close();
        } else {
            step();
            step();
        }
        if at(region(22).entry, a) == at(region(22).entry, 5) {
            step();
            step();
            have result == a or result == -1 by {
                close();
            }
            close();
        } else {
            step();
            step();
        }
        if at(region(25).entry, a) == at(region(25).entry, 6) {
            step();
            step();
            have result == a or result == -1 by {
                close();
            }
            close();
        } else {
            step();
            step();
        }
        if at(region(28).entry, a) == at(region(28).entry, 7) {
            step();
            step();
            have result == a or result == -1 by {
                close();
            }
            close();
        } else {
            step();
            step();
        }
        if at(region(31).entry, a) == at(region(31).entry, 8) {
            step();
            step();
            have result == a or result == -1 by {
                close();
            }
            close();
        } else {
            step();
            step();
        }
        if at(region(34).entry, a) == at(region(34).entry, 9) {
            step();
            step();
            have result == a or result == -1 by {
                close();
            }
            close();
        } else {
            step();
            step();
        }
        if at(region(37).entry, a) == at(region(37).entry, 10) {
            step();
            step();
            have result == a or result == -1 by {
                close();
            }
            close();
        } else {
            step();
            step();
        }
        if at(region(40).entry, a) == at(region(40).entry, 11) {
            step();
            step();
            have result == a or result == -1 by {
                close();
            }
            close();
        } else {
            step();
            step();
            step();
            have result == a or result == -1 by {
                close();
            }
            close();
        }
    }
}
```

```expect
pass
```
