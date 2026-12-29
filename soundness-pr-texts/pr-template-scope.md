# Keep a scope while the C++ export instantiates templates

The C++ importer crashed on some class templates with an array field when an object of the class was copied. The exporter instantiates templates after Clang has finished parsing, when Clang has no translation-unit scope left, and Clang needs one to declare `memcpy` for the copy. The exporter now provides that scope while it instantiates.

The new test runs the exporter on these templates: each is now exported or refused with a message. Existing captures are unchanged, so the exporter version stays the same. The verifier still refuses a class that embeds another object after a value of an abstract type, so no new proofs open.

Tests: the full gate (8 tests timed out beside other work and pass when rerun alone), Clippy, the importer tests and the 20 nightly template tests. The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
