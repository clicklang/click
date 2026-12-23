# A returned struct keeps the name of an unrelated read

`make_pair` returns a struct in a new temporary. No pointer holds the
temporary's address, so `*q`, read through a pointer another call returned, is
the same read before and after `make_pair`, and a fact stated before the call
is exactly the one `deduce` cites after it.

```c filename=unrelated_read.c
struct pair { int first; int second; };

int *find(int *p) {
    return p;
}

struct pair make_pair(int x) {
    struct pair made;
    made.first = x;
    made.second = x;
    return made;
}

int f(int *p) {
    int *q = find(p);
    int n = make_pair(1).first;
    return *q + n;
}
```

```click
verifying "unrelated_read.c";

int32* find(int32* p) {
    ensures result == p;
}

struct pair make_pair(int32 x) {
    ensures result.first == x;
}

int32 f(int32* p) {
    views p[0..1];
    requires *p == 7;
    ensures result == 8;
} by {
    step_until(call(make_pair, 0).entry);
    let found = call(make_pair, 0).entry;
    have *q == 7 by close();
    step();
    have *q == 7 by deduce(at(found, *q) == 7);
    step_until(function.exit);
    close();
}
```

```expect
pass
```
