# Sequential returning branches share one nesting level

`f` allocates twelve cells. If an allocation fails, the proof checks that
the failure arm frees the earlier cells and returns `-1`. The surviving
arm takes over the remaining tactics at the same depth. All twelve
`branch` tactics are siblings, so the limit of eleven nested regions
does not apply to this sequence.

```c filename=sequential_returning_branches.c
void *malloc(unsigned long size);
void free(void *ptr);

int f(void) {
    int *p0 = malloc(sizeof(int));
    if (p0 == 0) {
        return -1;
    }
    int *p1 = malloc(sizeof(int));
    if (p1 == 0) {
        free(p0);
        return -1;
    }
    int *p2 = malloc(sizeof(int));
    if (p2 == 0) {
        free(p0);
        free(p1);
        return -1;
    }
    int *p3 = malloc(sizeof(int));
    if (p3 == 0) {
        free(p0);
        free(p1);
        free(p2);
        return -1;
    }
    int *p4 = malloc(sizeof(int));
    if (p4 == 0) {
        free(p0);
        free(p1);
        free(p2);
        free(p3);
        return -1;
    }
    int *p5 = malloc(sizeof(int));
    if (p5 == 0) {
        free(p0);
        free(p1);
        free(p2);
        free(p3);
        free(p4);
        return -1;
    }
    int *p6 = malloc(sizeof(int));
    if (p6 == 0) {
        free(p0);
        free(p1);
        free(p2);
        free(p3);
        free(p4);
        free(p5);
        return -1;
    }
    int *p7 = malloc(sizeof(int));
    if (p7 == 0) {
        free(p0);
        free(p1);
        free(p2);
        free(p3);
        free(p4);
        free(p5);
        free(p6);
        return -1;
    }
    int *p8 = malloc(sizeof(int));
    if (p8 == 0) {
        free(p0);
        free(p1);
        free(p2);
        free(p3);
        free(p4);
        free(p5);
        free(p6);
        free(p7);
        return -1;
    }
    int *p9 = malloc(sizeof(int));
    if (p9 == 0) {
        free(p0);
        free(p1);
        free(p2);
        free(p3);
        free(p4);
        free(p5);
        free(p6);
        free(p7);
        free(p8);
        return -1;
    }
    int *p10 = malloc(sizeof(int));
    if (p10 == 0) {
        free(p0);
        free(p1);
        free(p2);
        free(p3);
        free(p4);
        free(p5);
        free(p6);
        free(p7);
        free(p8);
        free(p9);
        return -1;
    }
    int *p11 = malloc(sizeof(int));
    if (p11 == 0) {
        free(p0);
        free(p1);
        free(p2);
        free(p3);
        free(p4);
        free(p5);
        free(p6);
        free(p7);
        free(p8);
        free(p9);
        free(p10);
        return -1;
    }
    free(p0);
    free(p1);
    free(p2);
    free(p3);
    free(p4);
    free(p5);
    free(p6);
    free(p7);
    free(p8);
    free(p9);
    free(p10);
    free(p11);
    return 18;
}
```

```click
verifying "sequential_returning_branches.c";

int f() {
    ensures result == 18 or result == -1;
} by {
    step();
    step();
    branch {
        true => {
            step();
            close();
        }
        false => {}
    }
    step();
    step();
    branch {
        true => {
            step();
            step();
            close();
        }
        false => {}
    }
    step();
    step();
    branch {
        true => {
            step();
            step();
            step();
            close();
        }
        false => {}
    }
    step();
    step();
    branch {
        true => {
            step();
            step();
            step();
            step();
            close();
        }
        false => {}
    }
    step();
    step();
    branch {
        true => {
            step();
            step();
            step();
            step();
            step();
            close();
        }
        false => {}
    }
    step();
    step();
    branch {
        true => {
            step();
            step();
            step();
            step();
            step();
            step();
            close();
        }
        false => {}
    }
    step();
    step();
    branch {
        true => {
            step();
            step();
            step();
            step();
            step();
            step();
            step();
            close();
        }
        false => {}
    }
    step();
    step();
    branch {
        true => {
            step();
            step();
            step();
            step();
            step();
            step();
            step();
            step();
            close();
        }
        false => {}
    }
    step();
    step();
    branch {
        true => {
            step();
            step();
            step();
            step();
            step();
            step();
            step();
            step();
            step();
            close();
        }
        false => {}
    }
    step();
    step();
    branch {
        true => {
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
            close();
        }
        false => {}
    }
    step();
    step();
    branch {
        true => {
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
            close();
        }
        false => {}
    }
    step();
    step();
    branch {
        true => {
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
            close();
        }
        false => {}
    }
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
    close();
}
```

```expect
pass
```
