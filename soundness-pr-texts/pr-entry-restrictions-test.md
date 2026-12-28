# Drop a mutex transfer from the entry-restriction test

`documented_entry_restrictions_report_contract_errors` fails in the nightly suite. It still expects `mutex_helper_transfers_rejects_missing_state.md` to be refused as a contract error ("requires one matching named protected state transfer").

Commit 5f3846842f changed that on purpose: mutex guards now move through ordinary resource contracts, so the program is refused at the unlock step with "unlock requires an owned instance of `counter_state`", and the mdtest expects that message.

This takes the entry out of the list. The mdtest still checks that the program is refused.

Tests: the test fails on master at exactly this entry and passes with the change. `scripts/check.sh` and the full nightly suite were not run locally.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
