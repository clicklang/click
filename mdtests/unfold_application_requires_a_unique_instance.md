# A resource application cannot choose between instances with equal arguments

```c filename=unfold_ambiguous_instance.c
void keep(void) {}
```

```click
resource marker() { field value: int32; }

verifying "unfold_ambiguous_instance.c";

void keep() {
    owns left: marker();
    owns right: marker();
} by {
    unfold(marker());
}
```

```expect
fail: matches more than one held resource; use the intended instance name
```
