# Row 335, second patch (bef4bc6116 on 443d0b9f7a)

`t.py BASE,NEW [regex]` writes and verifies the programs. Names starting `F_`, `R3F_` ... `V6F_` must be refused,
`T` ones are correct. `V2` to `V6` are new: loop exits, lengths known by facts, other widths.
`RND=n` and `R5=n` add random programs. `ms.py` checks the labels natively.
Result files hold name, base result, new result. `S` names a folder with `bin/click-BASE`, `p17/`.
