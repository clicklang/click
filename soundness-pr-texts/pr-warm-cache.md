# Compile two crates at a time when warming the build cache

After each merge, a push to `master` builds the test targets and saves the build cache that pull requests start from. Since 01:14 UTC on 28 December, every such run that wasn't cancelled has failed, so no newer cache has been saved.

In the six failures checked, the runner was shut down during "Warm the build cache" (exit code 143), with no compile error. The pull request build failed the same way until it was limited to two crates at a time, because compiling more at once can run the runner out of memory. This gives the push build the same limit.

The memory cause is inferred from that match; the logs don't state it. The first push to `master` after this merges will show whether it works.

**Tests:** the workflow file parses, and the step has the new setting. This step runs only on pushes to `master`, so this pull request's own checks don't exercise it.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
