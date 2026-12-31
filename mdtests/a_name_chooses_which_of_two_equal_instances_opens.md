# a name chooses which of two equal instances opens

Two `r(0)` are separate resources, each with its own pointer. Naming them in the
contract lets the proof open either one first.

```c filename=a_name_chooses_which_of_two_equal_instances_opens.c
int32 f(void) {
    return 0;
}
```

```click
resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }

verifying "a_name_chooses_which_of_two_equal_instances_opens.c";

int32 f() {
    consumes s: r(0);
    consumes t: r(0);
    ensures result == 0;
} by {
    let { q: a } = unfold(s);
    unfold(cell(a));
    let { q: c } = unfold(t);
    unfold(cell(c));
    step();
    close();
}
```

```expect
pass
```
