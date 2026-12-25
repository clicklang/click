Expansion now also writes the member for elements of one-dimensional scalar array members and for members of struct array elements.

Passing `&gs.r[1]` or `&ga[1].b` to a function verified, but the expanded proof was refused, because expansion printed the address without the member it is narrowed to. `a_struct_member_address_argument_expands_as_the_member` covers `gs.r[1]`, `ga[0].b`, `ga[1].b` and `ga[1].r[2]`.

Two-dimensional member arrays (`&gs.m[1][2]`) and arrays of structs inside a struct (`&gs.q[1].d`) still fail as before.
