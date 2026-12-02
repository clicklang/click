# An open iterated resource can be rearranged after function exit

The outer resource is opened before return. The proof can extract and restore
one slot after the C body has finished, then fold the outer resource.

```c filename=indexed_unfold_after_function_exit.c
void f(int *data, int *occupied, int capacity, int index) { }
```

```click
resource cells(data: int32*, occupied: int32*, capacity: int32) {
    owns occupied[0..capacity];
    forall (k: int32) where 0 <= k and k < capacity {
        if occupied[k] == 0 {
            owns data[k..k + 1];
        }
    }
}

verifying "indexed_unfold_after_function_exit.c";

void f(int32* data, int32* occupied, int32 capacity, int32 index) {
    owns cells(data, occupied, capacity);
    requires 0 <= index; requires index < capacity; requires occupied[index] == 0;
} by {
    unfold(cells(data, occupied, capacity));
    step_until(function.exit);
    unfold(cells(data, occupied, capacity)[index]);
    fold(cells(data, occupied, capacity)[index]);
    fold(cells(data, occupied, capacity));
    close();
}
```

```expect
pass
```
