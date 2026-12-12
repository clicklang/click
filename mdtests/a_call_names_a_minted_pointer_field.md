# A call names a pointer model field it returns

The caller can name the exact pointer in a produced resource through its field.

```c filename=remember.c
static int32 singleton = 0;
int32* get_pointer() { return &singleton; }
void remember(int32* p) {}
void caller() {
    int32* p = get_pointer();
    remember(p);
}
```

```click
verifying "remember.c";
resource token() { field link: int32*; }
int32* get_pointer() { ensures result == &singleton; } by {
    step_until(function.exit); close();
}
void remember(int32* p) { produces held: token(); ensures held.link == p; } by {
    step_until(function.exit); let held = fold(token(), { link: p });
}
void caller() { produces held: token(); ensures true; } by {
    step(); step(); step(); let { held: held } = step(remember);
    have held.link == p by close();
}
```

```expect
pass
```
