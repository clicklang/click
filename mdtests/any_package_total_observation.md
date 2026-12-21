# A mismatched observation is empty

```click
theorem observe(i: int32, u: uint32, n: Integer) {
    ensures unpack<int32>(pack(i)) == Option<int32>::Some(i);
    ensures unpack<int32>(pack(u)) == Option<int32>::None;
    ensures unpack<Integer>(pack(n)) == Option<Integer>::Some(n);
    ensures unpack<type>(pack(type(int32))) == Option<type>::Some(type(int32));
    ensures unpack<any>(pack(pack(i))) == Option<any>::Some(pack(i));
}
```

```expect
pass
```
