# Split the slow test of calls and loops beside unrelated arrays

One scaling test measured both a call and a loop and took 21 to 30 seconds of the 30 allowed, so it timed out in some gate runs on a 4-core machine. Each half is now its own test, with the same programs, sizes and bounds. Smaller sizes would not do: up to 16 arrays, the test also passes without the change it guards (#8157). Tests: both new tests pass, in about 12 seconds each. The full gate was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
