# `program::x` under a binder named `x` reads the program variable

A quantifier, `let`, match arm or fold that binds `x` hides the parameter from
the bare name. The qualified name still reads the parameter, in a contract, in
a proof, inside `old(..)` and at a recorded point.

```c filename=program_name_under_a_binder_reads_the_program_variable.c
int32 f(int32 x) { return 0; }
```

```click
verifying "program_name_under_a_binder_reads_the_program_variable.c";

spec enum Item { Empty, Full(int32) }

int32 f(int32 x) {
    requires x == 1;
    ensures forall (x: int32) { x == 5 implies program::x == 1 };
} by {
    have forall (x: int32) { x == 5 implies program::x == 1 } by { intro() { intro() { close(); } } }
    have forall (x: int32) { x == 5 implies old(program::x) == 1 } by { intro() { intro() { close(); } } }
    have forall (x: int32) { x == 5 implies at(function.entry, program::x) == 1 } by { intro() { intro() { close(); } } }
    have (let x: int32 = 5; program::x) == 1 by { close(); }
    have (let x: int32 = 5; old(program::x)) == 1 by { close(); }
    have (match Item::Full(5) { Item::Empty => 1, Item::Full(x) => program::x }) == 1 by { close(); }
    have (0..1).fold(0, |a, x| { program::x }) == 1 by { close(); }
    step();
    close();
}
```

```expect
pass
```
