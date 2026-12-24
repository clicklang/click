# An inferred local keeps its width in queries and evaluated calls

```c filename=set.c
int32 set_seven(uint8 input) { return 7; }
```

```click
verifying "set.c";

function first<T>(a: T, b: T) -> T { a }

int32 set_seven(uint8 input) {
    ensures result == 7;
    ensures type_of(let v = input; first(v + 1, v)) == type(uint8);
    ensures tag(pack(let v = input; first(v + 1, v))) == type(uint8);
    ensures tag(pack(let v = 7u8; v)) == type(uint8);
    ensures tag(pack(let v = 7u8; let a = v; first(a + 1, a))) == type(uint8);
    ensures tag(pack(let v = 7u8; to_integer(first(v + 1, v)))) == type(Integer);
    ensures tag(pack(let v = input as uint32; first(v, v + 1))) == type(uint32);
    ensures (let v = 255u8; (v + 1 : uint8)) == 0u8;
}
```

```expect
pass
```
