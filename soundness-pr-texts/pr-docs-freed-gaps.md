# List two known gaps in the freed-pointer check

Adds two items to the list in `docs/concepts/undefined-behavior.md` of uses of a freed pointer that Click does not refuse:

- a pointer that `memcpy` copied into or out of memory the function was given;
- a pointer whose block a call may have freed through an abstract resource, with the two ways to write the contract so that the use is refused.

Only the documentation changes.


🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
