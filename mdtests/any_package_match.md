# Proof arms recover the package and distinguish failure

```click
theorem tagged(a: any) {
    requires tag(a) == type(int32);
    ensures tag(a) != type(uint32) by {
        match a {
            pack<int32>(x) => {
                have a == pack(x);
                have tag(a) == type(int32);
                close();
            }
            _ => {
                have tag(a) != type(int32);
                close();
            }
        }
    }
}

theorem known_tag(a: any) {
    requires tag(a) == type(int32);
    ensures unpack<int32>(a) != Option<int32>::None by {
        match a {
            pack<int32>(x) => { close(); }
            _ => { close(); }
        }
    }
}

theorem other_tag(a: any) {
    requires tag(a) != type(int32);
    ensures unpack<int32>(a) == Option<int32>::None by {
        match a {
            pack<int32>(x) => { close(); }
            _ => { close(); }
        }
    }
}

theorem selected(a: any, i: int32) {
    requires a == pack(i);
    ensures unpack<int32>(a) == Option<int32>::Some(i);
}
```

```expect
pass
```
