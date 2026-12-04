# `close()` reads a definition condition from a typed premise

`close()` proves `ok(left) == 1` from `ok(Tree::Node(color, left, right)) ==
1` the way it would be written by hand: `if` the goal holds, close; otherwise
unfold `ok` to the `0` its definition gives when `ok(left) != 1`, which
contradicts the premise. The premise is raised from its kernel fact, so its
`1` is a typed `int32` constant rather than the written literal; the
definition's end values are compared by value, so both spellings select the
route.

```click
spec enum Color { Red, Black }
spec enum Tree { Empty, Node(Color, Tree, Tree) }

function ok(tree: Tree) -> int32
    decreases tree
{
    match tree {
        Tree::Empty => 1,
        Tree::Node(color, left, right) =>
            if ok(left) == 1 {
                if ok(right) == 1 {
                    match color { Color::Red => 1, Color::Black => 1, }
                } else { 0 }
            } else { 0 },
    }
}

theorem ok_left(color: Color, left: Tree, right: Tree) {
    requires ok(Tree::Node(color, left, right)) == 1;
    ensures ok(left) == 1;
}
```

```expect
pass
```
