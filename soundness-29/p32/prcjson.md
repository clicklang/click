# State parse_string's escape length step in the cJSON proof

## What was wrong

`integrations/cjson/cjson-parse-string-tokens.click` fails in the nightly. A `close()` in the `parse_string` loop stops at its 2,000,000-unit search budget. Its goal is `input_pointer + 6 == input_buffer->content + r`; the proof already has `sequence_length == 6` and the same equation for `input_pointer + sequence_length`.

## The change

The proof states the missing step, that `input_pointer + 6` is `input_pointer + sequence_length`, and rewrites with it. The branch at 12 gets the same. Two lines of the proof change; the C, the contracts and the limits do not.

The nightly of 28 December passed and that of 29 December failed at this tactic. Which merge between them made the search grow was not determined.

## Checks

- `integrations/cjson/verify.sh` with a build of this commit: all 33 proof files verify, this one included
- `scripts/check.sh` was not run: it does not cover this file, and nothing else changes

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
