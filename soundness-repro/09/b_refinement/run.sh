#!/usr/bin/env bash
set -e
git init -q . ; git config user.email a@b.c; git config user.name x
cat > compare.c <<'K'
int32 compare(int32 left, int32 right) {
    return left - right;
}
K
cat > apply.c <<'K'
int32 apply(int32 (*callback)(int32, int32), int32 left, int32 right) {
    int32 result;
    result = callback(left, right);
    return result;
}
K
cat > caller.c <<'K'
int32 compare(int32 left, int32 right);
int32 apply(int32 (*callback)(int32, int32), int32 left, int32 right);

int32 caller() {
    int32 result;
    result = apply(compare, 40, 2);
    return result;
}
K
cat > project.click <<'K'
verifying "compare.c";
verifying "apply.c";
verifying "caller.c";

contract int32 Comparator(int32 left, int32 right) {
    requires 0 <= left;
    requires 0 <= right;
    requires right <= left;
    ensures result == left - right;
}

int32 compare(int32 left, int32 right) {
    requires 0 <= left;
    requires 0 <= right;
    requires right <= left;
    ensures result == left - right;
}

int32 apply(int32 (*callback)(int32, int32), int32 left, int32 right) {
    requires Comparator(callback);
    requires 0 <= left;
    requires 0 <= right;
    requires right <= left;
    ensures result == left - right;
}

theorem compare_is_comparator() {
    ensures Comparator(&compare) by {
        reveal(Comparator(&compare));
        close();
    }
}

int32 caller() {
    ensures result == 38;
} by {
    apply(compare_is_comparator());
}
K
git add *.c project.click; git commit -qm base
"$CLICK" verify project.click || { echo BASELINE-FAILED; exit 91; }
sed -i 's/return left - right;/return 0;/' compare.c
python3 - <<'P'
s=open('project.click').read(); a,b=s.split('int32 compare(',1)
b=b.replace('ensures result == left - right;','ensures result == 0;',1); open('project.click','w').write(a+'int32 compare('+b)
P
git diff --stat
echo "== full verify (expected refusal)"; cp project.click full.click; if "$CLICK" verify full.click; then echo FULL-VERIFY-ACCEPTED; exit 92; fi; rm full.click
echo "== changed-since"; "$CLICK" verify --changed-since HEAD project.click
