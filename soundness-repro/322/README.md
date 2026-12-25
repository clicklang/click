# Row 322 attack programs

`F_`: the claim is false. `T_`: the claim is true. Verdicts of `click verify`
on master f9b0b5d7d7 and on b31c62bf2d (unchanged at 3a50753bb5).

| program | master | fix |
|---|---|---|
| rust, c-stale, c-freed, c-freed-address | accepted | refused |
| programs/F_afree.md | accepted | refused |
| programs/F_br.md | accepted | refused |
| programs/F_bump.md | accepted | refused |
| programs/F_ens.md | accepted | refused |
| programs/F_entry.md | accepted | refused |
| programs/F_local.md | accepted | refused |
| programs/F_loop.md | accepted | refused |
| programs/F_mix.md | accepted | accepted (false assumption under the documented meaning of a moves clause) |
| programs/F_nest.md | accepted | refused |
| programs/F_poke.md | accepted | refused |
| programs/F_req.md | accepted | refused |
| programs/F_wrap.md | accepted | refused |
| programs/T_aback.md | accepted | accepted |
| programs/T_akeep.md | accepted | accepted |
| programs/T_akeep_neq.md | accepted | accepted |
| programs/T_br.md | accepted | accepted |
| programs/T_ghost.md | accepted | accepted |
| programs/T_local.md | accepted | accepted |
| programs/T_loop.md | accepted | accepted |
| programs/T_loop_inv.md | accepted | accepted |
| programs/T_nop.md | accepted | accepted |
| programs/T_other.md | accepted | accepted |
| programs/T_owns.md | accepted | accepted |
| programs/T_plain.md | accepted | accepted |
| programs/T_struct.md | accepted | refused (loss) |
| programs/T_two.md | accepted | refused (loss) |
| programs/T_views.md | accepted | accepted |
