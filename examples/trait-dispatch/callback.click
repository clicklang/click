import "model.click";
verifying "callback.c";

contract T Swap<T: Copy + Replace>(T* p, T x) {
    owns *p;
    ensures result == old(*p);
    ensures *p == Replace::stored<T>(x);
}

int replace(int* p, int x) {
    owns *p;
    ensures result == old(*p);
    ensures *p == Replace::stored<int32>(x);
} by {
    reveal(Replace::stored<int32>(x));
    step_until(function.exit);
}

theorem implementation() {
    ensures Swap<int32>(&replace) by {
        reveal(Swap<int32>(&replace));
        close();
    }
}

int dispatch(int (*method)(int*, int), int* p, int x) {
    requires Swap<int>(method);
    owns *p;
    ensures result == old(*p);
    ensures *p == Replace::stored<int32>(x);
}

int exchange(int* p, int x) {
    owns *p;
    ensures result == old(*p);
    ensures *p == x;
} by {
    apply(implementation());
    reveal(Replace::stored<int32>(x));
    step_until(function.exit);
}

uint32 reset(uint32 (*method)(uint32*, uint32), uint32* p, uint32 x) {
    requires Swap<uint32>(method);
    owns *p;
    ensures result == old(*p);
    ensures *p == 0u32;
} by {
    reveal(Replace::stored<uint32>(x));
    step_until(function.exit);
}
