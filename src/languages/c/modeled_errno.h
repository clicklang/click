/* Linux x86-64 error numbers and the hosted errno lvalue. */
#ifndef _ERRNO_H
#define _ERRNO_H 1
int *__errno_location(void);
#define errno (*__errno_location())
#define ENOENT 2
#define EINTR 4
#define EAGAIN 11
#define ENOMEM 12
#define EINVAL 22
#define EFBIG 27
#define EDOM 33
#define ERANGE 34
#define ENOSYS 38
#define EILSEQ 84
#endif
