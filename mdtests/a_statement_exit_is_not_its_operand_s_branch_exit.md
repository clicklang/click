# A statement's exit is not its operand's branch exit

The call in the condition makes `&&` a branch region of its own. `*p` is 4
when that region ends and 1 when the `if` statement does.

```c filename=statement_exit_operator_false.c
int32 g(int32 a) { return a + 1; }
int32 f(int32 m, int32* p) {
    *p = 4;
    if (m == 4 && g(m) == 5) {
        *p = 1;
    }
    *p = m == 4 ? g(m) : 0;
    switch (m == 4 || g(m) == 5) {
    case 1: *p = 9; break;
    default: *p = 8;
    }
    return 0;
}
```

```click
verifying "statement_exit_operator_false.c";

int32 g(int32 a) {
    requires a < 100;
    ensures result == a + 1;
}

int32 f(int32 m, int32* p) {
    owns *p;
    requires m == 4;
    ensures at(statement(1).exit, *p) == 4;
}
```

```expect
fail: at(statement(1).exit, *p) == 4
```
