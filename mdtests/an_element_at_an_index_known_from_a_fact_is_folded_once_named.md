# An element at an index known from a fact is folded once named

The stores write `p[i]` and `p[j]`; that they are `p[0]` and `p[1]` is only a fact. The
proof says that the written element is `defined`, that the two addresses are equal, and
then that the element is `defined` under the name the resource uses. At index 0 the
equality is not needed.

```c filename=an_element_at_an_index_known_from_a_fact_is_folded_once_named.c
void f(int *p, int i, int j) { p[i] = 1; p[j] = 2; }
```

```click
verifying "an_element_at_an_index_known_from_a_fact_is_folded_once_named.c";
resource arr(p: int32*, n: int32) { owns p[0..n]; }
void f(int32* p, int32 i, int32 j) { requires i == 0; requires j == 1; consumes uninitialized(p[0..2]); produces arr(p, 2); ensures 0 == 0; } by { step(); have defined(p[i]) by { close(); } have defined(p[0]) by { close(); } step(); have defined(p[j]) by { close(); } have &p[1] == &p[j] by { rewrite(j, 1); close(); } have defined(p[1]) by { close(); } step_until(function.exit);  fold(arr(p, 2)); close(); }
```

```expect
pass
```
