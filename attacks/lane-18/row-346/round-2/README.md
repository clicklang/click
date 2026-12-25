# Row 346, second round

Attacks on `attacks/lane-17/row-313/instance-moments.patch` at 4c097b4d5d,
applied to master 86e7443cde (tree 390081558c).

- `*_F` makes a false claim and must be refused; `*_T` is the same program
  without it and must verify.
- `rust/`: rename a `.click` file to `v.click` beside `v.rs` and run
  `click capture v.click` first.
- `cpp/`: an mdtest whose destructor writes the length inside a `with` scope.
  `zz_dt_in` and `zz_dt_out` make the false claim; `zz_dt_t` does not.
- `newly-refused/`: true claims master accepts and the patch refuses. Each
  names an open resource inside its own scope.
- `messages/`: correct programs refused, on master too, with an unhelpful
  message: a `with` naming a held resource through an equal pointer, and a
  loop inside a `with` scope.
