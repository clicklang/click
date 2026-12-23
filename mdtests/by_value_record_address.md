# A by-value record has a single address

Use the same two adjacent fields while the private copy is live and at a
recorded point after the return. The two ranges cover its eight bytes.

```c filename=slots.c
struct slots {
    int x;
    int y;
};

int first(struct slots pair) {
    return pair.x;
}
```

```click
import click::separation;
verifying "slots.c";

int32 first(struct slots pair) {
    ensures result == old(pair.x);
} by {
    let start = statement(0).entry;
    have contains(memory(((&pair) as (uint8 *))[0..4]) * memory(((&pair) as (uint8 *))[4..8]), memory(((&pair) as (uint8 *))[0..8])) by {
        apply(separation::contains_joined_ranges(((&pair) as (uint8 *)), (0 : int32), 4, 8));
    }
    step_until(function.exit);
    have contains(memory(at(start, (&pair) as (uint8 *))[0..4]) * memory(at(start, (&pair) as (uint8 *))[4..8]), memory(at(start, (&pair) as (uint8 *))[0..8])) by {
        apply(separation::contains_joined_ranges(at(start, (&pair) as (uint8 *)), (0 : int32), 4, 8));
    }
    close();
}
```

```expect
pass
```
