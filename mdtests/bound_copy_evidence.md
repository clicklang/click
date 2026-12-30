# A user bound can require a copyable key

The key supplies the value bounds for the proof and for the nested
resource. Passing its ticket still consumes one permission.

```click
bound Key<T> extends Copy<T> {}
instance Key<int32> {}

predicate droppable<D: TrivialDrop>(x: D) { true }

theorem accepts<K: Key>(x: K) {
    ensures droppable<K>(x) by { reveal(droppable<K>(x)); close(); }
}

abstract resource ticket<T: Copy>();
resource entry<K: Key>() { owns ticket<K>(); }

contract void Take() {
    consumes ticket<int32>();
}
contract void TakeEntry() {
    consumes entry<int32>();
}

theorem use_key(callback: void (*)()) executes callback() {
    requires Take(callback);
    ensures TakeEntry(callback) by {
        unfold(entry<int32>());
        step(Take);
        close();
    }
}
```

```expect
pass
```
