# Say what `defined` of a read claims

The reference said a read's conditions are the same as in execution. `defined(p[i])` is about the storage at the address: live, and holding an initialized value of the type read. It doesn't claim that `p` may reach it, so `defined((&d->x)[1])` can hold where the C read is refused. The language reference and the viewability page now say so. No code changes.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
