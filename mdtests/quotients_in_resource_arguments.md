# Quotients and remainders in resource arguments

The caller opens a page, lends its ticket and closes the page with that
same ticket. The two index expressions are specification terms. Even at
zero width they denote the same values on both sides of the call.

```c filename=pages.c
void inspect(uint64 n, uint64 width) {}
void visit(uint64 n, uint64 width) { inspect(n, width); }
```

```click
verifying "pages.c";

abstract resource ticket(page: uint64, slot: uint64);

resource page(n: uint64, width: uint64) {
    owns ticket(n / width, 1u64 + n % width);
}

void inspect(uint64 n, uint64 width) {
    owns ticket(n / width, 1u64 + n % width);
}

void visit(uint64 n, uint64 width) {
    owns page(n, width);
} by {
    unfold(page(n, width));
    step_until(function.exit);
    fold(page(n, width));
}
```

```expect
pass
```
