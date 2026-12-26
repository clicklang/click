# Row 322: programs checked against 02b40c6624

Testing material, not for merge. Verdicts are for master 1a66d52592, then for lane 16's 02b40c6624.
Every `expect` block says `pass`; read the table instead.

| Files | Claim | Master | 02b40c6624 |
|---|---|---|---|
| `false-*.md` | false | verifies (except `body-proved-with-moves-in`, which is refused as written) | refused |
| `lost-array-fact-one-call.md`, `-loop.md` | true | verifies | refused |
| `lost-array-fact-*-way-round.md` | true | verifies | verifies |
| `lost-read-after-31-calls.md` | true | verifies | refused, out of budget |
| `lost-read-after-16-calls-still-verifies.md` | true | verifies | verifies, at about 66 times the work |
| `lost-sealed-in-another-owner.md` | true | verifies | refused, a documented limit |
