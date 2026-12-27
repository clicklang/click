# Decision: comparing two pointers inside a called function (row 401)

**The gap.** `free(p)` leaves other copies of `p` stale. If a later `malloc`
reuses the address, C gives no meaning to comparing the stale copy with the new
pointer, and GCC may answer "different" although the addresses are equal. Click
refuses that comparison when it can see the new block. It cannot see it inside
a function that is given both pointers, so there it can still prove a result
that the compiled program does not give.

**When it goes wrong.** A caller keeps a pointer from a freed block, passes it
with a new one to a function that compares them, and the compiler inlines that
function.

## Option 1: document the gap (my lean)

No proof changes. The gap stays in the "known unsound gaps" list of
`docs/concepts/undefined-behavior.md`, where it is today.

## Option 2: ask for a condition (variant B)

A function comparing two pointers it does not both hold must state that they
are one pointer or at different addresses. Click prints the line to add.

**Example 1: the function.** Refused without the `requires`:

    int same(int *q, int *r) { return q == r; }

    int32 same(int32* q, int32* r) {
        requires q == r or address(q) != address(r);
        ensures result == 0 or result == 1;
    }

**Example 2: a field.** The same line, about the loaded pointer:

    int is_left(struct node *n, struct node *parent) {
        return parent && parent->left == n;
    }

    int32 is_left(struct node* n, struct node* parent) {
        views parent->left;
        requires parent->left == n or address(parent->left) != address(n);
        ensures result == 0 or result == 1;
    }

**Example 3: a caller.** `g(a, b)` calls `same(a, b)`. If it owns one and views
the other, nothing is needed. If it owns both, it needs two lines:

    have separate(memory(a[0..1]), memory(b[0..1])) by close();
    have address(a) != address(b) by close();

If it only views both, we found no proof.

**Cost.**

- 923 of the 2,528 correct test programs with such a comparison and no cast
  are refused. 769 of them verify after the printed line is pasted; 154 do not.
- 22 repo files are refused: 21 are repaired by contract or proof lines, with
  no C change, and 1 is not repaired.

**Possible repairs, estimated and not built.**

- Let a call prove this condition by itself when both pointers are shown live:
  about 30 lines. It covers all of example 3.
- Print the line in the 33 cases that print none: about 20 lines.
- 95 of the 154 name a local variable. Some can be restated about a parameter;
  a pointer that is loaded or returned inside the function cannot.

## Why I lean to option 1

The failure needs three things together (a kept stale pointer, a callee, and
inlining), while option 2 asks for an extra line on ordinary `q == r`. I found no
sound cheaper form: only the caller knows that a pointer may be stale, and it
can pass it inside a struct or a global.

If you choose option 2, I would build the 30-line call repair with it.
