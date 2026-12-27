# Using memory and closing a `with` under an equal pointer's name

Written against 24e495bdef. `F_` must be refused and `T_` is correct. The first half tries to carry the bounds of
one object to a pointer that only has the same address (one past an array's end, a neighbouring field). The
second half closes a `with` under another name, after the cell that names it has changed.
`requires a + 4 == b` puts both ranges in one object, so `T_past_one` is right; the `F_call_*` callers show that
separate arrays cannot meet it.

`second-round/` tries the same address with other bounds (a struct and its first field), other resource arguments,
two members of one resource, and loops. Twenty of them need a cast Click refuses to parse, so they show nothing.
