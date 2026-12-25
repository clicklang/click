verifying "319_q_p_by_contract.c";
extern int32* get(int32* p) { produces uninitialized(result[0..1]); ensures result == p; }
extern void put(int32* p) { consumes p[0..1]; }
int32 f(int32* p) { consumes p[0..1]; ensures 0 == 0; }
