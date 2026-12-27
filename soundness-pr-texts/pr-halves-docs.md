# Say what a proof can do with exchanged halves

The Rust reference said the two halves of one `split_at_mut` may be exchanged. The import accepts that, but after `mem::swap(&mut l, &mut r)` no proof can use either half yet. The paragraph now says so, and that halves of two different splits are refused.

Only `scripts/check.sh --docs-only` was run; it passes.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
