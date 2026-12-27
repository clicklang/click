# Row 380: a list's first node used after a call or loop frees the list

Run on release builds of `6b72d677cb` and its master `d5098900f2`.

- `false/X.click` uses a pointer that may be into a freed block. `X__twin.click` is
  the same program without that use, so a refusal of `X` is not a weak proof.
- `true/` holds correct programs, with four single-block controls (`block_*`,
  `iflist_to_abstract`) that show how master treats a block handed away.

| Set | Master | 6b72d677cb |
|---|---|---|
| False accepted, of 49 | 47 | 19 |
| Twins accepted, of 49 | 49 | 49 |
| Correct accepted, of 35 (controls left out) | 35 | 31 |
