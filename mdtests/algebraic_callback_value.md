# A callback contract takes an algebraic value

```c filename=callback.c
int apply(int (*f)(void), int x) { return f(); }
```
```click
verifying "callback.c";

spec enum Choice { Left, Right(int32), }
function code(c: Choice) -> int32 {
    match c { Choice::Left => 1, Choice::Right(n) => n, }
}

contract int32 Chosen() {
    let choice: Choice;
    ensures result == code(choice);
}

int32 apply(int32 (*f)(), int32 x) {
    requires Chosen(f, { choice: Choice::Right(x) });
    ensures result == x;
} by {
    step();
    step();
    close();
}
```

```expect
pass
```
