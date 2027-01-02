# A declared view excludes a counted owner

Even viewing just the second integer rules out ownership of the pair.
The view can come before or after the folded owner.

```c filename=view.c
void view(int *x, int n) {}
void partial(int *x, int n) {}
```

```click
verifying "view.c";
resource cell(x: int32*) { owns *x; }
resource bag(x: int32*, n: int32) { owns n of cell(x); }

void view(int32* x, int32 n) {
    owns bag(x, n);
    views *x;
    ensures n == 0;
} by {
    have n == 0 by close();
    step_until(function.exit);
    close();
}

resource pair(x: int32*) { owns x[0..2]; }
resource pairs(x: int32*, n: int32) { owns n of pair(x); }

void partial(int32* x, int32 n) {
    views x[1];
    owns pairs(x, n);
    ensures n == 0;
}
```

```expect
pass
```
