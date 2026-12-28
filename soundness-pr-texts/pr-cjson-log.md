# Show why a cJSON proof failed in the nightly log

When a cJSON proof fails, the nightly often shows only its name. The job log prints the last 40 lines and the report starts after the last CMake line, but `integrations/cjson/verify.sh` builds the library a second time after most of its proofs, which pushes the message out of both. The Dec 27 nightly does not say why `cjson-parse-string-tokens.click` failed for this reason.

The script now repeats the first 25 lines of each failing proof's output just before the final `failed:` line. Which proofs run, how they run and the exit status are unchanged.

Limit: if several proofs fail, the 40-line job log can still cut off the earlier ones; the report keeps up to 80 lines.

Tests: ran a copy of the script on a small stand-in C project, with a real refused Click proof substituted for one sidecar. With a failure in the first group, the old script leaves no reason in the last 40 lines and the new one does. A failure in the second group is also shown, both failures exit 1, and a run with none exits 0. Not run on cJSON itself, and `scripts/check.sh` was not run, since only this script changes.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
