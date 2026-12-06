# A conditional with a fold branch takes the Integer branch's type

A range fold whose initial value and step contain only unsuffixed numerals has
no type of its own, like a numeral. As a branch of an `if` whose other branch
is Integer, it takes the Integer type, the same as it does as an operand of
Integer arithmetic. The whole conditional is Integer, so it lowers as one
mathematical term and equals its copy.

```click
theorem a_fold_branch_beside_an_integer_branch(b: Integer) {
    ensures (if b > 0 { (0..2).fold(0, |acc, k| { acc + 1 }) } else { b }) ==
        (if b > 0 { (0..2).fold(0, |acc, k| { acc + 1 }) } else { b }) by {
        close();
    }
}
```

```expect
pass
```
