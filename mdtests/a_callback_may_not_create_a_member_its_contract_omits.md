# A callback may not create a member its contract omits

`grab` adds a counted reference. A caller through `Keeps` would go on using the
old count.

```c filename=example.c
struct object { int32 refs; };
void grab(struct object *obj);
```

```click
authorized resource object_ref(obj: struct object*) {}
resource object_control(obj: struct object*) {
    owns obj->refs;
    owns authority(object_ref(obj));
    fact obj->refs == count(object_ref(obj));
}

verifying "example.c";

contract void Keeps(struct object* obj) {
    requires obj->refs < 100;
    owns object_control(obj);
}
extern void grab(struct object* obj) {
    requires obj->refs < 100;
    owns object_control(obj);
    produces object_ref(obj);
}
theorem grab_is_keeps() {
    ensures Keeps(&grab) by { reveal(Keeps(&grab)); close(); }
}
```

```expect
fail: the source contract leaves a resource that the target contract does not return
```
