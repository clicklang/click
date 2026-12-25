`project_config_selects_pthread_without_sidecar_profile_directives` sets up a project config and a sidecar that select different C targets, and checks that the conflict is refused. Since #7752, `read_click_project` refuses it, with the same message. The test still expected reading to succeed and a later call to refuse, so it panicked on an `unwrap`.

It now expects the refusal from `read_click_project` and checks the same text, `project config`.

Test only; no verifier change. This is a nightly-only test, so the ordinary gate did not catch it.

**Checks.** All 24 `inputs` tests in `click-verifier` pass with nightly tests enabled. `scripts/check.sh` was not run locally.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
