# A match over C fields compares with a C value

`Step`'s variants carry `int32` fields, so each arm of the `match` yields an
`int32` and the whole expression compares with the `int32` parameter `a`.
The comparison's type check used to read every arm binding as a
mathematical Integer, having no datatype schema, and refused this with
"mathematical Integer expressions cannot be compared with C values". Each
binding takes its variant field's type instead.

```click
spec enum Step { Next(int32), Stay(int32), }

theorem the_step_holds_its_value(a: int32, s: Step) {
    requires s == Step::Next(a);
    ensures (match s { Step::Next(x) => x, Step::Stay(x) => x }) == a;
}
```

```expect
pass
```
