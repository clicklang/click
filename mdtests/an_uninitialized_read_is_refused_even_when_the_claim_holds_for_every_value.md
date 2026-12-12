# An uninitialized read is refused even when the claim holds for every value

A read the facts do not show initialized owes its definedness to checking,
and no fact discharges that obligation for storage no statement wrote. The
read is refused at its own step, so even `ensures result == result`, which
holds for any value the read could produce, cannot be proved through it.
`mdtests/an_unwritten_element_of_a_million_element_uninitialized_automatic_array_has_no_value.md`
covers a claim about the value itself.

```c filename=an_uninitialized_read_is_refused_even_when_the_claim_holds_for_every_value.c
int32 last(void) {
    int32 items[4];
    return items[3];
}
```

```click
verifying "an_uninitialized_read_is_refused_even_when_the_claim_holds_for_every_value.c";

int32 last() {
    ensures result == result;
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: is missing prerequisite (undefined behavior: read of uninitialized storage)
```
