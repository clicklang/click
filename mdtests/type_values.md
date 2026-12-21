# A type is a specification value

Quotation preserves nominal identity and the arguments even of an empty
constructor. A type value can itself be an argument, a field, or a result.

```click
import "type_values_module.click";

spec enum First<T> { Empty, }
spec enum Second<T> { Empty, }

spec enum Label { Mark(type), }

function read_label(k: Label) -> type {
    match k {
        Label::Mark(a) => a,
    }
}

function element_kind<T>(xs: First<T>) -> type {
    type(T)
}

function first_kind(pair: (type, type)) -> type {
    let (a, b) = pair;
    a
}

theorem witness<T>(value: T) {
    ensures type(T) == type(T);
}

theorem quoted_types() {
    ensures type(type) == type(type) by {
        apply(witness(type(int32)));
        close();
    }
    ensures read_label(Label::Mark(type(int32))) == type(int32) by {
        reveal(read_label(Label::Mark(type(int32))));
        close();
    }
    ensures type(int) == type(int32);
    ensures type(int32) != type(uint32);
    ensures type(int32*) != type(void*);
    ensures type(Imported<int32>) != type(First<int32>);
    ensures type(First<int32>) != type(Second<int32>);
    ensures type(List<List<type>>) != type(List<List<Integer>>);
    ensures type((int32, uint32)) != type((uint32, int32));
    ensures element_kind(First<type>::Empty) == type(type) by {
        reveal(element_kind(First<type>::Empty));
        close();
    }
    ensures type(First<int32>) != type(First<uint32>);
    ensures element_kind(First<int32*>::Empty) == type(int32*) by {
        reveal(element_kind(First<int32*>::Empty));
        close();
    }
    ensures first_kind((type(type), type(Integer))) == type(type) by {
        reveal(first_kind((type(type), type(Integer))));
        close();
    }
}
```

```expect
pass
```
