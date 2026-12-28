# A binder named `result` reads its own value

Each inner `result` is the binder's. Outside its scope the name is the value the
function returns.

```c filename=run.c
int g(int n) { return 1; }
int h(int n) { return n; }
```

```click
verifying "run.c";

spec enum Maybe { None, Some(int32) }

function same(x: int32) -> int32 { x }

int32 g(int32 n) {
    ensures let result = 2; result == 2;
    ensures match Maybe::Some(2) { Maybe::None => 0, Maybe::Some(result) => result } == 2;
    ensures forall (result: int32) { result == 5 implies result != 1 };
    ensures forall (result: int32) { same(result) == result };
    ensures match pack((2 : int32)) { pack<int32>(result) => result, _ => 0, } == 2;
    ensures result == 1;
}

int32 h(int32 n) {
    ensures (forall (result: int32) { result == result }) and result == n;
    ensures let result = result; result == n;
}
```

```expect
pass
```
