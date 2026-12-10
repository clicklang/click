/* Reincluding <assert.h> refreshes assert according to the current NDEBUG. */
#undef assert
#ifdef NDEBUG
#define assert(condition) do { } while (0)
#else
void __builtin_abort(void);
#define assert(condition) do { if (!(condition)) __builtin_abort(); } while (0)
#endif
