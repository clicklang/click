Title: State the ruled-out cases in the one-byte UTF-16 proof branch

The closing step of the `utf16_literal_to_utf8` proof used 1,814,476 of the 2,000,000 units one smart step may spend. A small, unrelated verifier change could have pushed it over and made the cJSON proofs fail.

Nearly all of that went on finding that a code below 128 is in neither of the two larger ranges. The other branches of the proof already state this for their ranges; this adds the same short steps (13 lines) to the one-byte branch.

Only the proof changes; the claims, contracts and C are the same.

| | before | after |
|---|---|---|
| That closing step | 1,814,476 units | too small to be listed by `click profile` |
| Largest step in the file | 1,814,476 | 725,576 |
| All tactic work in the file | 18,659,124 | 16,973,177 (-9%) |

Checks: all 33 cJSON files verify with a build of this commit. Not run locally: `scripts/check.sh` and the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
