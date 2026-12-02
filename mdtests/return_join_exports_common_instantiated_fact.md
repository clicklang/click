# Returned proof arms keep their common specialization

Both arms add the same ground fact. The returned-state continuation uses it.

```c filename=return_instantiated_fact.c
int pick(int value, int flag) {
    return value;
}
```

```click
verifying "return_instantiated_fact.c";

function identity(k: int32) -> int32 { k }

int32 pick(int32 value, int32 flag) {
    requires forall (k: int32) { identity(k) == k };
    ensures identity(result) == result;
} by {
    step();
    if flag == 0 {
        instantiate(forall (k: int32) { identity(k) == k }, result);
    } else {
        instantiate(forall (k: int32) { identity(k) == k }, result);
    }
    close();
}
```

```expect
pass
```
