/* What C declares in <stdarg.h>. glibc takes `__gnuc_va_list` from it. */
typedef __builtin_va_list va_list;
typedef __builtin_va_list __gnuc_va_list;
#undef va_start
#define va_start(list, last) __builtin_va_start(list, last)
#undef va_end
#define va_end(list) __builtin_va_end(list)
#undef va_arg
#define va_arg(list, type) __builtin_va_arg(list, type)
#undef va_copy
#define va_copy(to, from) __builtin_va_copy(to, from)
