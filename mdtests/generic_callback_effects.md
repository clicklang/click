# A selected callback writes through an owned cell

A proof with a symbolic callee opens a generic resource, transfers its
cell to a callback, and folds the returned memory. The callback specifies
both the previous value and the new one. Its type argument selects the
pure model for the write. The two spellings of the signed integer must
select the same contract, including in the explicit step.

```click
bound Update<T> {
    function next(x: T) -> T;
}
function identity(x: int32) -> int32 { x }
instance Update<int32> { function next = identity; }

resource cell<T: Copy>(p: T*) { owns *p; }

contract T Write<T: Copy + Update>(T* p, T x) {
    owns *p;
    ensures result == old(*p);
    ensures *p == Update::next<T>(x);
}

contract int32 Wrapped(int32* p, int32 x) {
    owns cell<int32>(p);
    ensures result == old(*p);
    ensures *p == x;
}

theorem wrap(method: int32 (*)(int32*, int32)) executes method(int32* p, int32 x) {
    requires Write<int>(method);
    ensures Wrapped(method) by {
        reveal(Update::next<int32>(x));
        unfold(cell<int32>(p));
        step(Write<int32>);
        fold(cell<int32>(p));
        close();
    }
}
```

```expect
pass
```
