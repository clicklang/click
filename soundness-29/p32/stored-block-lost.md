# A block stored in memory is lost when the same call frees one of the caller's blocks

Correct programs that master d5098900f2 refuses. Not filed anywhere else.

`relk(a[0])` gives `missing resource fact owns blk(at(<state A>, a[0]))`.

**Two blocks taken, the second stored in `o[0]`:**

```c filename=t.c
void gput(int **o, int *p, int *q);
void relk(int *p);
int f(int **a, int *p, int *q) { gput(a, p, q); relk(a[0]); return 0; }
```
```click
verifying "t.c";
resource blk(p: int32*) { owns p[0..4]; owns allocation(p, 16); fact p != 0; }
extern void gput(int32** o, int32* p, int32* q) { owns o[0..1]; consumes blk(p); consumes blk(q); produces blk(o[0]); ensures o[0] == q; }
extern void relk(int32* p) { consumes blk(p); }
int32 f(int32** a, int32* p, int32* q) { owns a[0..1]; consumes blk(p); consumes blk(q); ensures 0 == 0; }
```

**One block freed, the one at `o[0]` kept:**

```c filename=t.c
void gput(int **o, int *p);
void relk(int *p);
int f(int **a, int *p) { gput(a, p); relk(a[0]); return 0; }
```
```click
verifying "t.c";
resource blk(p: int32*) { owns p[0..4]; owns allocation(p, 16); fact p != 0; }
extern void gput(int32** o, int32* p) { owns o[0..1]; consumes blk(p); owns blk(o[0]); }
extern void relk(int32* p) { consumes blk(p); }
int32 f(int32** a, int32* p) { owns a[0..1]; consumes blk(a[0]); consumes blk(p); ensures 0 == 0; }
```

## Cause

The returned resource names `a[0]` as it was when the call took effect, before the free. All pointers the
caller was given share one storage bucket, so freeing `p` counts as touching every read through any of
them, and `a[0]` after the call gets another name. A plain `free(p)` handles this: it publishes that each
pointer cell the function still holds kept its value (`free_heap_block_and_owned_pointer_frames`). A call's
free goes through `free_heap_block_with_owned_frame`, which drops that list, and the cell isn't in it
anyway, because the call may just have written it.

It doesn't happen when the function made the block at `p` itself, or when the contract leaves open whether
`p` was freed.

## Effect on row 381

With `ensures o[0] != p` the free becomes definite, so this program, accepted on master, is refused:

```c filename=t.c
void gput(int **o, int *p);
void relk(int *p);
int f(int **a, int *p) { gput(a, p); relk(a[0]); return 0; }
```
```click
verifying "t.c";
resource blk(p: int32*) { owns p[0..4]; owns allocation(p, 16); fact p != 0; }
extern void gput(int32** o, int32* p) { owns o[0..1]; consumes blk(p); produces blk(o[0]); ensures o[0] != p; }
extern void relk(int32* p) { consumes blk(p); }
int32 f(int32** a, int32* p) { owns a[0..1]; consumes blk(p); ensures 0 == 0; }
```

## Possible repair

When a call definitely frees a block, publish for each pointer cell that a returned resource is named
through, and that the call's returned resources own, that it kept its value across the free. The call owns
that cell afterwards, so it isn't in the freed block. The fact would relate two states inside one call,
and it needs a form that can be written in a proof. Not built.
