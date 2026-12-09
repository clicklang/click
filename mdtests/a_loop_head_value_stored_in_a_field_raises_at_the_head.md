# A loop-head value stored in a field raises at the head

After `while (i < n) i = i + 1;` the loop's exit facts read `i` at the
loop head. `out->end = i;` then stores that value in a field. At the
return no local holds it. The value itself is named by `at(loop(0).head, i)`,
and the folded `outcome.model` names the constructor containing it.
`out->end` names the C cell read at return.

```c filename=a_loop_head_value_stored_in_a_field_raises_at_the_head.c
struct span { int32 end; };
int32 scan(struct span* out, int32 n) {
    int32 i = 0;
    while (i < n) {
        i = i + 1;
    }
    out->end = i;
    return 0;
}
```

```click
verifying "a_loop_head_value_stored_in_a_field_raises_at_the_head.c";

spec enum ScanOutcome {
    Reached(int32),
}

resource scan_result(out: struct span*) {
    field model: ScanOutcome;
    owns out->end;
}

int32 scan(struct span* out, int32 n) {
    requires 0 <= n;
    consumes out->end;
    produces outcome: scan_result(out);
    ensures outcome.model == ScanOutcome::Reached(out->end);
} by {
    step();
    step();
    loop {
        decreases n - i;
        invariant 0 <= i;
        invariant i <= n;
        initialize by { close(); }
        maintain by { step(); close(); }
    }
    step();
    let outcome = fold(scan_result(out), { model: ScanOutcome::Reached(i) });
    step();
    close();
}
```

```expect
pass
```
