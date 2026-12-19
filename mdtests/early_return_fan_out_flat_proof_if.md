# Sequential early returns expand as sibling branches

Only the false arm reaches the next C statement. Thirteen sequential splits
need just one level of proof nesting.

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
        branch {
            true => {
                step();
                have result == a or result == -1 by { close(); }
                close();
            }
            false => {}
        }
        step();
        step();
        branch {
            true => {
                step();
                have result == a or result == -1 by { close(); }
                close();
            }
            false => {}
        }
        branch {
            true => {
                step();
                have result == a or result == -1 by { close(); }
                close();
            }
            false => {}
        }
        branch {
            true => {
                step();
                have result == a or result == -1 by { close(); }
                close();
            }
            false => {}
        }
        branch {
            true => {
                step();
                have result == a or result == -1 by { close(); }
                close();
            }
            false => {}
        }
        branch {
            true => {
                step();
                have result == a or result == -1 by { close(); }
                close();
            }
            false => {}
        }
        branch {
            true => {
                step();
                have result == a or result == -1 by { close(); }
                close();
            }
            false => {}
        }
        branch {
            true => {
                step();
                have result == a or result == -1 by { close(); }
                close();
            }
            false => {}
        }
        branch {
            true => {
                step();
                have result == a or result == -1 by { close(); }
                close();
            }
            false => {}
        }
        branch {
            true => {
                step();
                have result == a or result == -1 by { close(); }
                close();
            }
            false => {}
        }
        branch {
            true => {
                step();
                have result == a or result == -1 by { close(); }
                close();
            }
            false => {}
        }
        branch {
            true => {
                step();
                have result == a or result == -1 by { close(); }
                close();
            }
            false => {}
        }
        branch {
            true => {
                step();
                have result == a or result == -1 by { close(); }
                close();
            }
            false => {}
        }
        step();
        have result == a or result == -1 by { close(); }
        close();
    }
}

```

```expect
pass
```
