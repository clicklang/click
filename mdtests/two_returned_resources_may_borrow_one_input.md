# Two returned resources may borrow one input

Each `ticket(q)` names the borrow it came from, so `run` keeps the cell lent
until `get` has consumed both, and writes it afterwards.

```c filename=two_returned_resources_may_borrow_one_input.c
void wrap(int *q) {}

int get(int *q) {
    return *q;
}

void set(int *q) {
    *q = 7;
}

int run(int *q) {
    *q = 42;
    wrap(q);
    int answer = get(q);
    set(q);
    return answer;
}
```

```click
resource answer(q: int32*) {
    owns *q;
    fact *q == 42;
}

resource ticket(q: int32*) {
    views answer(q);
}

verifying "two_returned_resources_may_borrow_one_input.c";

void wrap(int32* q) {
    views answer(q) as input;
    produces ticket(q) from input;
    produces ticket(q) from input;
} by {
    fold(ticket(q));
    fold(ticket(q));
    step_until(function.exit);
    close();
}

int32 get(int32* q) {
    consumes ticket(q);
    consumes ticket(q);
    ensures result == 42;
} by {
    unfold(ticket(q));
    observe(answer(q));
    step();
    close();
}

void set(int32* q) {
    consumes answer(q);
    produces *q;
} by {
    unfold(answer(q));
    step();
    step();
    close();
}

int32 run(int32* q) {
    consumes *q;
    ensures result == 42;
} by {
    step();
    fold(answer(q));
    step();
    step();
    step();
    step();
    step();
    step();
    close();
}
```

```expect
pass
```
