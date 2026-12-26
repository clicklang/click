# A resource can forward a weaker cleanup requirement

`entry` requires a copyable key. Its payload model only needs to be
droppable without cleanup. Both still carry exactly one permission.

```click
import click::option;

abstract resource token<T: TrivialDrop>();

resource entry<K: Copy, V: TrivialDrop>() {
    owns token<K>();
    owns token<V>();
}

contract int32 Spend() {
    consumes token<Integer>();
    consumes token<Option<Integer>>();
    ensures result == 1;
}

contract int32 SpendEntry() {
    consumes entry<Integer, Option<Integer>>();
    ensures result == 1;
}

theorem forward(callback: int32 (*)()) executes callback() {
    requires Spend(callback);
    ensures SpendEntry(callback) by {
        unfold(entry<Integer, Option<Integer>>());
        step(Spend);
        close();
    }
}
```

```expect
pass
```
