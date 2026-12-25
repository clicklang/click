# Row 328: programs that attack the fix

Pass absolute paths of the `click` binaries to compare. Set `CLICK_CHARON` and `RUST_MIN_STACK=8388608`.
Each script works in a new temporary directory.

- `bash borrowed.sh BIN...`: 50 claims about the bytes of a borrowed value. Each line starts with whether the claim is true or false.
- `python3 partial_1.py BIN...` (28) and `python3 partial_2.py BIN...` (29): a call takes or leaves part of a value unwritten, and the caller then reads it. These are not labelled true or false. `go.py` is their shared part.
- `python3 overwrite.py BIN...`: 32 callers that may rewrite the value after a call; labelled.

A `V` or `ACCEPTED` on a false claim is a hole.

Binaries passed together share one capture. A version before a3896bd437 records no sizes in it,
so run such a version by itself.
