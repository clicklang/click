/* Click's <locale.h>: the category constants of Linux and exactly the functions
 * that have a standard-library contract. `uselocale`
 * is not declared: no contract can state a locale that belongs to the calling
 * thread.
 */
#ifndef _LOCALE_H
#define _LOCALE_H 1
#ifndef NULL
#define NULL ((void*)0)
#endif
#define LC_CTYPE 0
#define LC_NUMERIC 1
#define LC_TIME 2
#define LC_COLLATE 3
#define LC_MONETARY 4
#define LC_MESSAGES 5
#define LC_ALL 6
#define LC_CTYPE_MASK (1 << LC_CTYPE)
#define LC_NUMERIC_MASK (1 << LC_NUMERIC)
#define LC_TIME_MASK (1 << LC_TIME)
#define LC_COLLATE_MASK (1 << LC_COLLATE)
#define LC_MONETARY_MASK (1 << LC_MONETARY)
#define LC_MESSAGES_MASK (1 << LC_MESSAGES)
typedef struct __locale_struct *locale_t;
char *setlocale(int category, const char *name);
locale_t newlocale(int category_mask, const char *name, locale_t base);
locale_t duplocale(locale_t locale);
void freelocale(locale_t locale);
#endif /* _LOCALE_H */
