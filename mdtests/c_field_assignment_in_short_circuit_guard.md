# A field assignment in a short-circuit guard runs only when selected

The guard reads the field and calls the fallback only when the field is null.
The right operand stores the converted call result and tests that same value.

```c filename=lazy_field_store.c
struct item { int32 value; };
struct holder { struct item *item; unsigned char code; };
int32 calls;

struct item *make_item(struct item *fallback) {
    calls = calls + 1;
    return fallback;
}

int32 select_item(struct holder *h, struct item *fallback) {
    if (h->item || (h->item = make_item(fallback)))
        return 1;
    return 0;
}

int32 select_code(struct holder *h, int32 enabled) {
    return enabled || (h->code = 256);
}
```

```click
verifying "lazy_field_store.c";

struct item *make_item(struct item *fallback) {
    owns calls;
    requires calls < 100;
    ensures calls == old(calls) + 1;
    ensures result == fallback;
}

int32 select_item(struct holder *h, struct item *fallback) {
    owns h->item;
    owns calls;
    requires calls < 100;
    ensures old(h->item) == 0 implies to_integer(calls) == to_integer(old(calls)) + 1;
    ensures old(h->item) != 0 implies calls == old(calls);
    ensures old(h->item) == 0 implies h->item == fallback;
    ensures old(h->item) != 0 implies h->item == old(h->item);
    ensures result == (if h->item == 0 { 0 } else { 1 });
} by {
    if h->item == 0 {
        step_until(statement(0).region(4).entry);
        have separate(memory(h->item), memory(calls));
        step();
        have separate(statement(0).region(4).footprint, memory(calls)) by {
            deduce(at(statement(0).region(4).entry, separate(memory(h->item), memory(calls))));
        }
        have exact(calls) == at(statement(0).region(4).entry, exact(calls)) by {
            preserve(memory(calls), statement(0).region(4));
        }
        have to_integer(calls) == to_integer(old(calls)) + 1;
        if fallback == 0 { step_until(function.exit); close(); }
        else { step_until(function.exit); close(); }
    } else {
        step_until(function.exit);
        close();
    }
}

int32 select_code(struct holder *h, int32 enabled) {
    owns h->code;
    ensures enabled == 0 implies to_integer(h->code) == 0;
    ensures enabled != 0 implies to_integer(h->code) == to_integer(old(h->code));
    ensures enabled == 0 implies result == 0;
    ensures enabled != 0 implies result == 1;
}
```

```expect
pass
```
