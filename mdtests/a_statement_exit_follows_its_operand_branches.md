# A statement's exit follows the branches of its operands

A call in an operand of `&&`, `||` or `?:` makes that operator a branch
region of its own, before the region that uses its value. The statement's
`.exit` is after the whole statement, not after the operator: after the `if`
or `switch` it decides, or after the store of its value.

```c filename=statement_exit_operator.c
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
verifying "statement_exit_operator.c";

int32 g(int32 a) {
    requires a < 100;
    ensures result == a + 1;
}

int32 f(int32 m, int32* p) {
    owns *p;
    requires m == 4;
    ensures at(statement(1).exit, *p) == 1;
    ensures at(statement(2).exit, *p) == 5;
    ensures at(statement(3).exit, *p) == 9;
}
```

```expect
pass
```
