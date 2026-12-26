Title: Expand two cJSON proof steps near the work limit

Two `close()` steps in `integrations/cjson/cjson-parse-string-mixed.click` used 98% and 91% of the 2,000,000-unit limit for one smart step, so a small change to the verifier could make them fail. This replaces both with the output of `click expand`.

No C, contract or claim changes. The generated lines are harder to read than the `close()` they replace.

- Before: 1,961,114 units (line 798) and 1,823,803 (line 511).
- After: neither is among the file's slow steps. The largest left is line 390, at 1,710,683.

`cjson-utf16-literal-to-utf8.click` also has a step at 91%. `click expand` fails on it, so it is unchanged here.

**Tested:** cJSON verifies, 33 of 33 functions, with a verifier built from master 724b83d924. Nothing under `src/` or `integrations/` changed between that commit and this branch's base, de08d24dc6. CI does not run cJSON. The full gate was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
