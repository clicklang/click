# A concrete use cannot justify a missing bound in a generic body

Even when the only caller uses integers, the wrapper must justify
`Copy` for every type its own declaration admits.

```click
abstract resource key<T: Copy>();

resource wrapper<U: TrivialDrop>() {
    owns key<U>();
}

contract void Store() {
    owns wrapper<int32>();
}
```

```expect
fail: resource `key` requires `U: Copy`
```
