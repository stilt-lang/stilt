/* A header outside the directory of kinds.h: its declarations don't count, and a struct that a
   function of kinds.h reaches is declared. */
#define OUTSIDE_MAX 3
struct outside_pair { int first, second; };
typedef struct outside_pair *outside_pointer;
int outside_count(void);
