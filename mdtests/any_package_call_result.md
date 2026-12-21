# A package can name the result of a selected call

```c filename=call.c
int take(int x);
int run(int x) { return take(x); }
```

```click
verifying "call.c";

extern int32 take(int32 x) {
    ensures result == x;
}

int32 run(int32 x) {
    ensures result == x;
} by {
    step_until(function.exit);
    have type_of(statement(0).call(take, 0).result) == type(int32) by close();
    have pack(statement(0).call(take, 0).result) == pack(x) by close();
    close();
}
```

```expect
pass
```
