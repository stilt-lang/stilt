/* What C declares in <stddef.h>, for the clang that reads headers for `stilt new --header`, whose
   archive holds no header. A C library includes it several times, asking for one name at a time. */
typedef __PTRDIFF_TYPE__ ptrdiff_t;
typedef __SIZE_TYPE__ size_t;
typedef __WCHAR_TYPE__ wchar_t;
#ifdef __need_wint_t
typedef __WINT_TYPE__ wint_t;
#endif
#ifndef STILT_MAX_ALIGN_T
#define STILT_MAX_ALIGN_T
typedef struct {
  _Alignas(__alignof__(long long)) long long integer;
  _Alignas(__alignof__(long double)) long double number;
} max_align_t;
#endif
#undef NULL
#define NULL ((void *)0)
#undef offsetof
#define offsetof(type, member) __builtin_offsetof(type, member)
