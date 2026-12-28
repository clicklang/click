# A `let` can name a returned record

A function returns a record by value, and a clause binds `result` with `let`
before reading its fields. The caller uses the clause.

```c filename=run.c
struct pair { int a; int b; };

struct pair make(int n) {
    struct pair made;
    made.a = 1;
    made.b = n;
    return made;
}

int first(void) {
    struct pair made;
    made = make(5);
    return made.a;
}
```

```click
verifying "run.c";

struct pair make(int32 n) {
    ensures let returned = result; returned.a == 1;
    ensures let returned = result; returned.b == n;
}

int32 first() {
    ensures result == 1;
}
```

```expect
pass
```
