# Preserving a cell named through a stored pointer

A cell named through a pointer read, `**slot`, is the cell of the pointer
the read's defining store wrote. `preserve` looks up the goal's reads, which
name that cell as `*fresh`, at the stored pointer's address.

```c filename=keep.c
void put(int **slot, int *fresh, int *other) {
    *slot = fresh;
    *other = 1;
}
```

```click
verifying "keep.c";
void put(int32** slot, int32* fresh, int32* other) {
    owns *slot;
    owns *fresh;
    owns *other;
    requires separate(memory(*fresh), memory(*other));
    ensures *fresh == old(*fresh);
} by {
    step();
    step();
    have separate(statement(1).footprint, at(statement(1).entry, memory(**slot))) by close();
    have *fresh == at(statement(1).entry, *fresh) by {
        preserve(at(statement(1).entry, memory(**slot)), statement(1));
    }
    step();
    close();
}
```

```expect
pass
```
