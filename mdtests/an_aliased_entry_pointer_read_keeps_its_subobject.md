# An alias of a complete entry pointer read retains its scalar bounds

`alias->link` is its own entry read: the requirement `first == alias` does not
rename it to `first->link`, since a read's name cannot depend on facts. Once the
proof relates the two reads, the read through the alias designates the same
`pair->first` subobject, so `link[1]` is still outside it, although the contract
views `pair->second`.

```c filename=probe.c
struct Pair { int32 first; int32 second; };
struct Holder { int32* link; };
int32 probe(struct Holder* first, struct Holder* alias, struct Pair* pair) {
    return alias->link[1];
}
```

```click
verifying "probe.c";
int32 probe(struct Holder* first, struct Holder* alias, struct Pair* pair) {
    requires first == alias;
    requires first->link == &pair->first;
    views first->link;
    views pair->first;
    views pair->second;
} by {
    have alias->link == &pair->first by { rewrite(alias, first); close(); }
    step_until(function.exit);
}
```

```expect
fail: outside
```
