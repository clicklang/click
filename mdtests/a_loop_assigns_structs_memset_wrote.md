# A loop assigns structs memset wrote

The padding is not known written after a pass, and the fields are: in a local,
in the elements of a local array, and in a heap block.

```c filename=a_loop_assigns_structs_memset_wrote.c
void *memset(void *, int, unsigned long);
struct pair {
    char tag;
    int value;
};
int local(void) {
    struct pair from;
    struct pair last;
    unsigned char *bytes = (unsigned char *)(void *)&last;
    int i;
    from.tag = 1;
    from.value = 2;
    memset(&last, 0, sizeof(last));
    i = 0;
    while (i < 3) {
        last = from;
        i = i + 1;
    }
    return bytes[4];
}
int array(void) {
    struct pair from;
    struct pair all[3];
    unsigned char *bytes = (unsigned char *)(void *)all;
    int i;
    from.tag = 1;
    from.value = 2;
    memset(all, 0, 3 * sizeof(struct pair));
    i = 0;
    while (i < 3) {
        struct pair *element = all + i;
        *element = from;
        i = i + 1;
    }
    return bytes[12];
}
void *malloc(unsigned long);
void free(void *);
int heap(void) {
    struct pair *last = malloc(sizeof(struct pair));
    struct pair from;
    unsigned char *bytes;
    int i;
    if (last == 0) return 0;
    bytes = (unsigned char *)(void *)last;
    from.tag = 1;
    from.value = 2;
    memset(last, 0, sizeof(*last));
    i = 0;
    while (i < 3) {
        *last = from;
        i = i + 1;
    }
    i = bytes[4];
    free(last);
    return i;
}
```

```click
verifying "a_loop_assigns_structs_memset_wrote.c";

int32 local() {
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 3 - to_integer(i);
        invariant 0 <= i and i <= 3;
    }
    step_until(function.exit);
    close();
}

int32 array() {
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 3 - to_integer(i);
        invariant 0 <= i and i <= 3;
    }
    step_until(function.exit);
    close();
}

int32 heap() {
    ensures 0 == 0;
} by {
    step();
    step();
    step();
    step();
    step();
    if last == 0 {
        step_until(function.exit);
        close();
    } else {
        step_until(loop(0).entry);
        loop {
            decreases 3 - to_integer(i);
            invariant 0 <= i and i <= 3;
        }
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```
