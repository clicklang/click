# A nested early-return proof `if` names the nesting bound

`g` allocates a cell, returns `-1` if the allocation fails, frees it, and
then returns `a` from the first of twelve sequential `if (a == k) return k;`
tests that matches. The proof spells each C test as a proof `if` and nests
the rest of the function in its `else` arm, so the `else` arms nest thirteen
deep. The expanded C branch reading of a proof `if` stops at the checked
region depth, eleven nested arms below the top.

With eleven tests the expanded reading applies and the proof verifies. With
twelve it used to stop reading silently, and the same proof `if` fell to the
branch route, which ends each arm at the C `if`'s join. The continuing `else`
arm then ran past its own end and failed with "`step()` ran past the end of
its branch body", so a step's meaning changed with an unrelated program size.
The bound now refuses the proof and names itself. Writing each `if` after the
previous one, as `click expand` does, does not nest and verifies at any size
(`early_return_fan_out_flat_proof_if.md`).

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
    ensures result == a or result == -1;
} by {
    step();
    step();
    if at(region(2).entry, p) == at(region(2).entry, 0) {
        step();
        step();
    } else {
        step();
        step();
        step();
        step();
        if at(region(7).entry, a) == at(region(7).entry, 0) {
            step();
            step();
        } else {
            step();
            step();
            if at(region(10).entry, a) == at(region(10).entry, 1) {
                step();
                step();
            } else {
                step();
                step();
                if at(region(13).entry, a) == at(region(13).entry, 2) {
                    step();
                    step();
                } else {
                    step();
                    step();
                    if at(region(16).entry, a) == at(region(16).entry, 3) {
                        step();
                        step();
                    } else {
                        step();
                        step();
                        if at(region(19).entry, a) == at(region(19).entry, 4) {
                            step();
                            step();
                        } else {
                            step();
                            step();
                            if at(region(22).entry, a) == at(region(22).entry, 5) {
                                step();
                                step();
                            } else {
                                step();
                                step();
                                if at(region(25).entry, a) == at(region(25).entry, 6) {
                                    step();
                                    step();
                                } else {
                                    step();
                                    step();
                                    if at(region(28).entry, a) == at(region(28).entry, 7) {
                                        step();
                                        step();
                                    } else {
                                        step();
                                        step();
                                        if at(region(31).entry, a) == at(region(31).entry, 8) {
                                            step();
                                            step();
                                        } else {
                                            step();
                                            step();
                                            if at(region(34).entry, a) == at(region(34).entry, 9) {
                                                step();
                                                step();
                                            } else {
                                                step();
                                                step();
                                                if at(region(37).entry, a) == at(region(37).entry, 10) {
                                                    step();
                                                    step();
                                                } else {
                                                    step();
                                                    step();
                                                    if at(region(40).entry, a) == at(region(40).entry, 11) {
                                                        step();
                                                        step();
                                                    } else {
                                                        step();
                                                        step();
                                                        step();
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    if at(region(2).entry, p) == at(region(2).entry, 0) {
        have result == a or result == -1 by { close(); }
        close();
    } else {
        if at(region(7).entry, a) == at(region(7).entry, 0) {
            have result == a or result == -1 by {
                close();
            }
            close();
        } else {
            if at(region(10).entry, a) == at(region(10).entry, 1) {
                have result == a or result == -1 by {
                    close();
                }
                close();
            } else {
                if at(region(13).entry, a) == at(region(13).entry, 2) {
                    have result == a or result == -1 by {
                        close();
                    }
                    close();
                } else {
                    if at(region(16).entry, a) == at(region(16).entry, 3) {
                        have result == a or result == -1 by {
                            close();
                        }
                        close();
                    } else {
                        if at(region(19).entry, a) == at(region(19).entry, 4) {
                            have result == a or result == -1 by {
                                close();
                            }
                            close();
                        } else {
                            if at(region(22).entry, a) == at(region(22).entry, 5) {
                                have result == a or result == -1 by {
                                    close();
                                }
                                close();
                            } else {
                                if at(region(25).entry, a) == at(region(25).entry, 6) {
                                    have result == a or result == -1 by {
                                        close();
                                    }
                                    close();
                                } else {
                                    if at(region(28).entry, a) == at(region(28).entry, 7) {
                                        have result == a or result == -1 by {
                                            close();
                                        }
                                        close();
                                    } else {
                                        if at(region(31).entry, a) == at(region(31).entry, 8) {
                                            have result == a or result == -1 by {
                                                close();
                                            }
                                            close();
                                        } else {
                                            if at(region(34).entry, a) == at(region(34).entry, 9) {
                                                have result == a or result == -1 by {
                                                    close();
                                                }
                                                close();
                                            } else {
                                                if at(region(37).entry, a) == at(region(37).entry, 10) {
                                                    have result == a or result == -1 by {
                                                        close();
                                                    }
                                                    close();
                                                } else {
                                                    if at(region(40).entry, a) == at(region(40).entry, 11) {
                                                        have result == a or result == -1 by {
                                                            close();
                                                        }
                                                        close();
                                                    } else {
                                                        have result == a or result == -1 by { close(); }
                                                        close();
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}
```

```expect
fail: checked execution-region recursion exceeds the supported depth of 11
```
