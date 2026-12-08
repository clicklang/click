# Equivalent comparisons within a compound conclusion

```click
function image(x: Integer) -> Integer { 0 }
theorem law(x: Integer, y: Integer) {
    requires x < y;
    ensures image(x) == image(y) and x < y by { reveal(image(x)); reveal(image(y)); close(); }
}
theorem test(a: Integer, b: Integer) {
    requires a < b;
    ensures image(b) == image(a) and b > a by { deduce(a < b); }
}
```
```expect
pass
```
