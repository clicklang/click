# Proving an interface does not refute a returned arm

The interface is true on both paths. Opening the resource establishes
no contradiction, so the first arm cannot silently discard its new state.

```c filename=possible.c
int id(int x) { return x; }
```

```click
verifying "possible.c";

resource cell() { field model: int32; }

int32 id(int32 x) {
    owns r: cell();
    ensures result == x;
    ensures r.model == old(r.model);
} by {
    step();
    if x == 1 ensuring { fact result == x; } then {
        unfold(r);
        if x == 2 {} else {}
        close();
    } else {}
    close();
}
```

```expect
fail: return if arm must restore its resource state before rejoining
```
