# Rows 347 and 353 (rows-347-353.patch at 723b9ea24e, on 443d0b9f7a)

`t.py BASE,NEW [regex]`: `F` programs read bytes or padding nobody wrote, `T` are correct.
`Fy_`/`Ty_`, `Fi_`/`Ti_` and `Fm_`/`Tm_` aim at a store at a variable index, struct indexes and `memset`.
`r.0c` is the base and `r.1` the patch for the first set; the others hold both. `md.347`: repository examples that differ.
