# A constructor arm can finish the enclosing loop iteration

The finishing constructor reaches the back edge in its arm. Only the other
constructor checks the interface and runs the shared proof.

```c filename=finish_loop_match.c
int count_down(int n, int *p) {
    while (n > 0)
        n--;
    return n;
}
```
```click
verifying "finish_loop_match.c";

spec enum Choice { Stop, KeepGoing(int32) }
resource cell(p: int32*) {
    field model: Choice;
    owns p[0..1];
}
predicate can_continue(choice: Choice) {
    match choice { Choice::Stop => false, Choice::KeepGoing(value) => true }
}

int32 count_down(int32 n, int32* p) {
    requires n >= 0;
    owns c: cell(p);
    ensures result == 0;
} by {
    loop {
        invariant n >= 0;
        owns c: cell(p);
        decreases n;
        maintain by {
            match c.model ensuring { fact can_continue(c.model); } {
                Choice::Stop => { finish(); step(); },
                Choice::KeepGoing(value) => {
                    have can_continue(c.model) by {
                        rewrite(c.model, Choice::KeepGoing(value));
                        reveal(can_continue(Choice::KeepGoing(value)));
                        close();
                    }
                },
            }
            have can_continue(c.model) by close();
            step();
        }
    }
    step();
    close();
}
```
```expect
pass
```
