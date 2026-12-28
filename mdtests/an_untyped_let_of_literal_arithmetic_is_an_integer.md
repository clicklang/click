# An untyped `let` of literal arithmetic is an Integer

An untyped `let` has its value's type. Arithmetic on unsuffixed literals
alone, such as `-3 * -3`, has no machine operand to take a meaning from, so
it is the exact Integer, as `mdtests/a_typed_let_gives_machine_arithmetic_its_meaning.md`
says of `let k = 5 + 3;`. A function contract's clauses read each such `let`
through a `let` binding, at that type.

```c filename=literal_lets.c
int eight(void) { return 8; }
int nine(void) { return 9; }
```

```click
verifying "literal_lets.c";

int eight() {
    let k = 5 + 3;
    ensures result == k;
}

int nine() {
    let k = -3 * -3;
    let j: int32 = 9;
    ensures result == k;
    ensures result == j;
}

theorem literal_products(a: int32) {
    let k = 8;
    let m = 2 * 4;
    ensures type_of(k) == type(Integer);
    ensures type_of(m) == type_of(k);
    ensures k == m;
}
```

```expect
pass
```
