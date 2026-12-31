# A pointer match cannot retype one arm

```c filename=choose.c
struct node { int value; };
struct other { int value; };
void choose(void) {}
```

```click
verifying "choose.c";

spec enum Choice { Absent, First(struct node*), Second(struct other*) }
spec enum NodeRef { At(struct node*) }
resource source() { field choice: Choice; }
resource target() { field model: NodeRef; }

void choose() {
    owns src: source();
    produces result: target();
    ensures true;
} by {
    step_until(function.exit);
    let result = fold(target(), {
        model: NodeRef::At(match src.choice {
            Choice::Absent => 0,
            Choice::First(p) => p,
            Choice::Second(q) => q as (void *) as (struct node *),
        })
    });
}
```

```expect
fail: algebraic initializer passes a pointer argument not shown to satisfy `is_a<struct node>`
```
