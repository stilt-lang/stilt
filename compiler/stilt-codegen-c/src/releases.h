/* What `lt_release` frees the objects of a program with (`releases.rs`), which `program.c` alone
 * holds, after `stilt.h`. */

/* Whether the current thread owns the pool that the C reaches. */
LT_INLINE int lt_owns_pool(void) {
    return LT_POOL_INLINE &&
           __atomic_load_n(&stilt_rt_pool.owner, __ATOMIC_RELAXED) == lt_thread();
}

/* What lt_release has still to do: the objects whose last references went and whose fields it
 * hasn't released, each linked to the next by its first word, and the bytes and the number of
 * the objects that it gave back to the pool, which the pool hasn't counted. */
typedef struct {
    u64 next;
    i64 bytes, objects;
} lt_dead;

/* Whether an object that threads don't share is a data object of the program's, rather than a
 * list, a string or an object that the runtime made for itself. Its kind and its flags are read
 * first, so that a string goes to the runtime after one test. */
LT_INLINE int lt_is_own_data(u64 o) {
    return *(u16 *)(o + LT_KIND) == LT_KIND_DATA && *(u16 *)(o + LT_TAG) < LT_RUNTIME_TAGS;
}

/* Whether a header word is that of a data object of the program's that threads don't share and
 * one reference reaches: rotated so that the tag is lowest, it is the tag and a count of 1. */
LT_INLINE int lt_is_last_data(u64 word) {
    return (word >> (8 * LT_TAG) | word << 16) - 0x10000 < LT_RUNTIME_TAGS;
}

/* Releases the reference that a field of an object lt_release frees holds. */
LT_INLINE void lt_let_go(lt_dead *d, u64 w) {
    if (!lt_is_pointer(w)) return;
    u64 word = lt_header(w);
    if (lt_is_last_data(word)) {
        *(u64 *)w = d->next;
        d->next = w;
    } else if (word & LT_SHARED_BIT) {
        stilt_rt_drop(w);
    } else {
        u32 rc = (u32)word;
        if (rc > 1) *(u32 *)(w + LT_RC) = rc - 1;
        else if (rc == 1) stilt_rt_drop(w);
    }
}

/* Gives the block of `size` bytes of an object that lt_release freed to the pool. */
LT_INLINE void lt_bury(lt_dead *d, u64 o, u64 size) {
    *(u64 *)o = stilt_rt_pool.heads[size / 8 - 1];
    stilt_rt_pool.heads[size / 8 - 1] = o;
    d->bytes += (i64)size;
    d->objects += 1;
}

/* Frees an object of a layout that lt_release has no case for, by its layout's bits, or by the
 * runtime when the object is a large one. */
LT_INLINE void lt_release_by_layout(lt_dead *d, u64 o) {
    u32 layout = *(u32 *)(o + LT_LAYOUT);
    if (layout & LT_LAYOUT_LARGE) {
        *(u64 *)o = 1;
        stilt_rt_drop(o);
        return;
    }
    u64 n = (u64)(31 - __builtin_clz(layout));
    for (u32 mask = layout ^ 1U << n; mask != 0; mask &= mask - 1)
        lt_let_go(d, *(u64 *)(o + LT_HEADER + 8 * (u64)__builtin_ctz(mask)));
    lt_bury(d, o, LT_HEADER + 8 * n);
}
