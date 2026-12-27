# Link the pthread restrictions by URL

`docs/internals/mutex-resource-contracts.md` links into `src/` with a relative path. The link checker allows relative links only inside `docs/`, so the nightly test `local_markdown_links_resolve` fails. This uses the GitHub URL instead.

Tested: `scripts/check.sh --docs-only`, and the nightly test `local_markdown_links_resolve`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
