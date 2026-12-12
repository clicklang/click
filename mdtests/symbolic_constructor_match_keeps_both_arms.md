# A symbolic match does not select an arm

```click
spec enum Color { Black, Red }
function choose(c: Color) -> Color {
    match c { Color::Black => Color::Red, Color::Red => Color::Black, }
}
theorem unknown(c: Color) {
    ensures choose(c) == Color::Red by {
        reveal(choose(c));
        close();
    }
}
```

```expect
fail: choose(c) == match c { Black => Color::Red, Red => Color::Black }
```
