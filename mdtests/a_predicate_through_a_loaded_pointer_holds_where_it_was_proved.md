# A predicate that reads through a loaded pointer keeps its state

`P(at(statement(1).exit, p))` still names the state the fact was proved in
after the block it reads is written.

```c filename=p.c
int pp(int **p) {
    int x = 7;
    p[0] = &x;
    x = 1;
    p[0] = 0;
    return x;
}
```

```click
verifying "p.c";

predicate P(p: int32**) { p[0][0] == 7 }

int32 pp(int32** p) {
    owns p[0..1];
    ensures result == 1;
} by {
    step();
    step();
    step();
    have P(p) by {
        reveal(P(p));
        close();
    }
    step();
    have P(at(statement(1).exit, p)) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
