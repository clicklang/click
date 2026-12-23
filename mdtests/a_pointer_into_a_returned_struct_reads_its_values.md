# A pointer into a returned struct reads the struct's values

`make_pair(3).values` points into the unnamed temporary the call returned, and
`same` hands that pointer back. A read through it has the same name as the
temporary's own bytes, so `first` keeps the value the contract gave
`values[0]`, and the product and the sum are known to fit.

```c filename=returned_array_member.c
struct pair { int values[2]; };

struct pair make_pair(int x) {
    struct pair made;
    made.values[0] = x;
    made.values[1] = x;
    return made;
}

int *same(int *q) {
    return q;
}

int f(void) {
    int first = *same(make_pair(3).values);
    int second = *same(make_pair(4).values);
    return first * 10 + second;
}
```

```click
verifying "returned_array_member.c";

struct pair make_pair(int32 x) {
    ensures result.values[0] == x;
}

int32* same(int32* q) {
    ensures result == q;
}

int32 f() {
    ensures result == 34;
}
```

```expect
pass
```
