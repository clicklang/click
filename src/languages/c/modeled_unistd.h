/* POSIX types and standard file descriptor numbers for hosted Linux. */
#pragma once
#include <sys/types.h>
typedef int pid_t;
#define STDIN_FILENO 0
#define STDOUT_FILENO 1
#define STDERR_FILENO 2
