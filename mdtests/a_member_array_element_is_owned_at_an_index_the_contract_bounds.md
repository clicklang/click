# a member array element is owned at an index the contract bounds

`requires` puts `i` inside `a`, so the clause may name the one element `q->a[i]`,
as it may name the range `q->a[i..i+1]`.

```c filename=t.c
struct in { int a[3]; int k; };
void set(struct in *q, int i, int x) { q->a[i] = x; }
int get(struct in *q, int i) { return q->a[i]; }
```

```click
verifying "t.c";

void set(struct in* q, int32 i, int32 x) {
    requires 0 <= i and i < 3;
    owns q->a[i];
    ensures q->a[i] == x;
}

int32 get(struct in* q, int32 i) {
    requires 0 <= i and i < 3;
    views q->a[i];
    ensures result == q->a[i];
}
```

```expect
pass
```
