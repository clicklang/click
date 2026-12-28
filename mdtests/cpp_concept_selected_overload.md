# A concept checks the expression but the second specialization reverses the order

Both overloads meet the syntax and exception requirements. Only the signed
policy orders the keys in the direction required by both method contracts.

```cpp filename=policy.cpp function=both profile=normal_only
bool earlier(int, int a, int b) noexcept {
    return a < b;
}

bool earlier(unsigned, int a, int b) noexcept {
    return b < a;
}

template<class T>
concept KeyOrder = requires(T policy, int a, int b) {
    { earlier(policy, a, b) } noexcept;
};

template<KeyOrder T> struct Search {
    T policy;

    bool before(int a, int b) const noexcept {
        return earlier(policy, a, b);
    }
};

bool both(const Search<int>& asc, const Search<unsigned>& desc, int a, int b) noexcept {
    return asc.before(a, b) && desc.before(a, b);
}
```

```click
verifying "policy.cpp";

bound Relation<K> {
    function lt(a: K, b: K) -> Bool;
}

function before(a: int32, b: int32) -> Bool { a < b }

instance Relation<int32> { function lt = before; }


bool earlier(int policy, int a, int b) {
    ensures result implies Relation::lt(a, b) by {
        reveal(Relation::lt(a, b));
    }
    ensures not result implies b <= a;
}

bool earlier(uint32 policy, int a, int b) {
    ensures result implies Relation::lt(b, a) by {
        reveal(Relation::lt(b, a));
    }
    ensures not result implies a <= b;
}

bool Search<int>::before(int a, int b) const {
    views this->policy;
    ensures result implies Relation::lt(a, b) by {
        reveal(Relation::lt(a, b));
    }
    ensures not result implies b <= a;
}

bool Search<unsigned int>::before(int a, int b) const {
    views this->policy;
    ensures result implies Relation::lt(a, b) by {
        reveal(Relation::lt(a, b));
    }
    ensures not result implies b <= a;
}

bool both(const Search<int>& asc, const Search<unsigned int>& desc, int a, int b) {
    views asc.policy;
    views desc.policy;
    ensures result implies Relation::lt(a, b) by {
        reveal(Relation::lt(a, b));
    }
}
```

```expect
fail: Search<unsigned int>::before
```
