# Repair the red-black tree proofs that #8046 stopped verifying

Since #8046, a read through the name that owns a cell is moved back across a call, and a read through a second, equal name is not. The two reads then sit in different states, and a fact about one no longer reaches the other. Seven proofs relied on that, or became too expensive, and no longer verify on master: `__rb_erase_color` in `integrations/linux-rbtree`, its twin in `examples/rbtree/rbtree-erase`, and the flip chain with its four generated rotations in the size augmentation. The PR gate didn't catch it because it runs neither the integrations nor the nightly-only examples.

This states the missing equalities as proof steps. In the flip chain it also folds the recolored parent words under the names that later goals use. No C or verifier changes.

## Checked

On e7658390956e: 13 linux-rbtree files with the saved capture, the example twin (48 proofs) and all 47 size-augmentation runs verify. The step closest to its limit uses 1,864,054 of 2,000,000 units; the same step used 1,891,172 before #8046. The full gate, the nightly suite and a fresh capture were not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
