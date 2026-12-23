# A package preserves the pointer type of a null argument

```click
function pointer_kind(value: any) -> int32 {
    match value {
        pack<int32*>(_) => 1,
        pack<uint8*>(_) => 2,
        _ => 3,
    }
}

function is_int(k: type) -> int32 {
    if k == type(int32) { 1 } else { 0 }
}

theorem typed_null() {
    ensures pointer_kind(pack(0 as (int32*))) == 1;
    ensures pointer_kind(pack(0u64 as (uint8*))) == 2;
    ensures pointer_kind(pack((0 : int32))) == 3;
    ensures pointer_kind(pack(0)) == 3;
    ensures pack(0) != pack((0 : int32));
    ensures pack(0 as (int32*)) != pack(0u64 as (void*));
    ensures is_int(type(int32)) == 1;
    ensures is_int(tag(pack(0 as (int32*)))) == 0;
}
```

```expect
pass
```
