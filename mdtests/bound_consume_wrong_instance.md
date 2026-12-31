# A consuming callback needs the permission for its exact instance

A contract with only a consuming clause still requires safe execution.
Both types below are copyable, but the ticket belongs to just one type.

```click
abstract resource ticket<T: Copy>();
contract void Take() { consumes ticket<int32>(); }
contract void Other() { consumes ticket<uint32>(); }

theorem change(callback: void (*)()) executes callback() {
    requires Take(callback);
    ensures Other(callback) by {
        step(Take);
        close();
    }
}
```

```expect
fail: missing resource fact `owns ticket<int32>()`
```
