# An untyped `let` binds a fold's initial value

A pure function may bind a value with `let` and no type annotation, here the
initial accumulator of a fold, as `count3` in `pure_click_functions.md` does.
Elaboration does not know the type of `initial`, but lowering binds it, so
unfolding `count1` lowers its defining equation with `initial` bound rather
than refusing it as an unbound name.

```c filename=count_first.c
int count_first(int p[1], int x) {
    int count;
    count = 0;
    if (p[0] == x) {
        count = count + 1;
    }
    return count;
}
```

```click
verifying "count_first.c";

function count1(p: int32[], x: int32) -> int32 {
    let initial = 0;
    (0..1).fold(initial, |acc, k| {
        acc + if p[k] == x { 1 } else { 0 }
    })
}

int32 count_first(int32 p[1], int32 x) {
    views p[0..1];
    ensures result == count1(p, x);
} by {
    step();
    step();
    if at(region(2).entry, p[0]) == at(region(2).entry, x) {
        step_until(function.exit);
        have (if p[0] == x { 1 } else { 0 }) == 1 by close();
        have result == count1(p, x) by {
            reveal(count1(p, x)); rewrite(count1(p, x), ((let initial = 0; (0..1).fold(initial, |acc, k| { (acc + (if p[k] == x { 1 } else { 0 })) })) as int32));
            rewrite(if p[0] == x { 1 } else { 0 }, 1);
            close();
        }
        close();
    } else {
        step_until(function.exit);
        have (if p[0] == x { 1 } else { 0 }) == 0 by close();
        have result == count1(p, x) by {
            reveal(count1(p, x)); rewrite(count1(p, x), ((let initial = 0; (0..1).fold(initial, |acc, k| { (acc + (if p[k] == x { 1 } else { 0 })) })) as int32));
            rewrite(if p[0] == x { 1 } else { 0 }, 0);
            close();
        }
        close();
    }
}
```

```expect
pass
```
