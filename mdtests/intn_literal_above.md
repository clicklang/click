# An inline literal must fit every signed word

```click
function bad<T: intn>() -> T { (128 : T) }
```

```expect
fail: at every signed width
```
