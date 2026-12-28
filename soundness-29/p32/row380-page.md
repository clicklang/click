# For your decision: row 380 narrowed, a list used after a call or loop freed it

```c
drop(p);          // takes the list at p
return p == q;    // p may point to a freed block

while (p != 0) { struct node *next = p->next; free(p); p = next; }
return q == 0;    // q pointed to the first node
```

**It narrows the gap and doesn't close it.** In one worker's set of 69 false programs, Click accepts 63 today
and 20 with the fix. Row 406 holds what is left.

**The gap.** A list may be empty, so Click doesn't know that taking it frees a block. It then
accepts using the pointer to the first node, and can prove results that compilers don't give.

**With the fix** Click refuses using that pointer after the call or loop, unless something the call or
loop gives back could own the node.

**Why it needs your yes.** It adds 441 net source lines, 270 of them in one new file. The changes it needed are on master.

**Correct programs lost:** 1 of the 46 I tried, 4 in a second worker's set, and none of 5,139 in a third's,
mostly random programs. In all five, a call keeps the list in an abstract resource that doesn't say it holds
the block, such as a queue known only by name, and the old pointer is then used or compared. Click already
refuses that when a plain block is handed over.

**Regained:** after a call returns `p` itself and the result is freed, other pointers can be used again.
Today Click refuses them, with or without lists.

**Cost:** about 50 to 80 units of work for each list given to a call. Loops cost up to 3.5% more in the
ones tried.

**Still accepted after it, though false** (the 20 of 69, row 406):
- Another list is given back or handed along, so it could own the node: `drop1(p, r)` where `r` is a second
  list, or `r = reverse(p); drop(r);`. One rule would close many of
  these, but it refuses push, append,
  insert and reverse, so it isn't in.
- The list is inside another object: a call frees `h` and its list, then the old `h->first` is used.
- The call gives back the list's header as a named resource, such as `owns hbox(h)`. The same contract with
  the header's parts written out is refused.
- A pointer to the second or a later node.
- A use inside the loop, in a pass after the one that freed the node.
