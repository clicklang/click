# A predicate cannot hide a population read inside another predicate call

```click
authorized resource ticket(owner: int32*) {}
predicate one(total: int32) { total == 1 }
predicate has_one(owner: int32*) {
    one(count(ticket(owner)))
}
```

```expect
fail: predicate `has_one` cannot read a resource count. Pass `count(...)` as an explicit `int32` argument at the call site
```
