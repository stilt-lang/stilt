/* One declaration of each kind that `stilt new --header` reads (c.header-declarations). */
#ifndef KINDS_H
#define KINDS_H

#include <stdarg.h>
#include <stddef.h>
#include "../outside.h"
#include "parts/part.h"

/** The most shapes. */
#define KINDS_MAX 16
#define KINDS_NAME "kinds"
#define KINDS_MASK (KINDS_MAX - 1)
#define KINDS_BIG 0xFFFFFFFFu
#define KINDS_LETTER 'k'
#define KINDS_HALF 0.5
#define KINDS_SQUARE(x) ((x) * (x))
#define KINDS_API extern

/** A colour. */
enum colour {
  COLOUR_RED,
  COLOUR_GREEN = 5, /**< Between them. */
  COLOUR_BLUE
};
#define COLOUR_FIRST COLOUR_RED

enum { LOOSE_ONE = 1, LOOSE_TWO };
/* No `int` holds it, so C gives it an unsigned type. */
enum { LOOSE_LARGE = 0x80000000 };

typedef enum { kModeFast = -1, kModeSlow } KindMode;

typedef struct point_s { int x, y; } Point;

/**
 * A node.
 *
 *     ex: a line that would be a doc example
 */
struct kind_node {
  struct kind_node *next;
  const char *name;
  enum colour colour;
  long count;
  double weights[3];
  Point at;
  void (*release)(void *);
  _Bool type;
};

struct kind_flags { unsigned on : 1; };
union kind_value { int whole; double part; };
typedef struct kind_opaque kind_opaque;
struct __attribute__((packed)) kind_packed { signed char tag; int value; };
struct kind_tail { int length; unsigned char bytes[]; };
struct kind_shape { struct { int width, height; } size; const int *corners; };
struct kind_either { int which; union { int whole; float part; }; };
struct kind_unreached { int x; };

/** Makes a node.
 *
 * `kindFree` frees it. */
KINDS_API struct kind_node *kindMake(const char *name, long count);
KINDS_API void kindFree(struct kind_node *node);
double XKindWeight(const struct kind_node *, size_t, KindMode type);
int kind_try(char *buffer, unsigned char **end, _Bool loud, int c, int escaping);
int kind_Try(const char *const names[], const void *data);
float type(signed char, short, unsigned long long);
int print(outside_pointer pair);

void kind_flag(struct kind_flags *flags, union kind_value *value, kind_opaque *opaque);
void kind_store(struct kind_packed *packed, struct kind_tail *tail);
void kind_draw(struct kind_shape *shape, struct kind_either *either, struct kind_later *later);

void kind_each(void (*call)(int), void *data);
int kind_printf(const char *format, ...);
int kind_vprintf(const char *format, va_list arguments);
Point kind_origin(void);
void kind_move(Point by);
void (*kind_handler(void))(int);
__int128 kind_wide(void);
static inline int kind_twice(int x) { return 2 * x; }
extern int kind_count;

#endif
