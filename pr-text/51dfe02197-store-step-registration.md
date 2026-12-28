# Register the store step scaling test's resources

`contextual_store_step_scales_with_unrelated_named_facts` runs only in the
nightly and has failed there since #8107, which requires a resource registration
before a proof opens. The test now registers its resources, as its neighbours do.
Test only.

The test passes when run by name. `scripts/check.sh` and Clippy pass on 51dfe02197. The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43Jbae6zgoXs2ih3rSv
