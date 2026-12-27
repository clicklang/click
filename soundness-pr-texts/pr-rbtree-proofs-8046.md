# Repair the red-black proofs that #8046 stopped verifying

#8046 stopped equating pointer reads kept across a call with their value before it. Three proofs outside the pull-request gate then failed: `rbtree_erase_color`, its example `rbtree_erase_color_flips_red_all`, and the size proofs patched by `size-kbuild.patch`. This states the cast each later step reads. No C, contract or claim changes. It needs the repair of joins and loop exits that landed just before it.

Tested: with that repair, all 47 size proofs and `rbtree_erase_color` verify, and `scripts/check.sh` passes.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
