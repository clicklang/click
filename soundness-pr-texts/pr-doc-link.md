# Link the modeled pthread specification by its published address

`docs/internals/mutex-resource-contracts.md` linked to a file outside `docs/`, which isn't published, so the nightly test `local_markdown_links_resolve` fails. The link came in with #8038. It now uses the repository address, as `worker-authority-protocol.md` does.

Tested: `scripts/check.sh --docs-only`, and the nightly test `local_markdown_links_resolve`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
