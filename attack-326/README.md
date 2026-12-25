# Rows 326, 330, 332: lane 9's 7725b2bd0b against 6908dc0935

Run with `../attack-7710/run.py`; the format is in `../attack-335/README.md`.
`n9.txt` and `n9b.txt` attack; `n9r.txt` and `n9r2.txt` look for repairs.
No false program is accepted, and 55 that the base accepts are refused.
Correct programs lost: a byte position in a held range with an index type other
than `int` (`v_uc`, `v_sl`, `v_ui`, `h_*_uT`), `h_*_mid`, `u_jlt`, `e_nd2`; and,
with a repair in `n9r.txt`, `h_*_el`, `u_jeq`, `u_el2b`.
