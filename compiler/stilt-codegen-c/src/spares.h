
/* The memory of a list that an assignment replaced, which a function keeps for the next list it
 * copies to write it (`spares.rs`): a list of the function's alone, or 0. */

/* Releases the reference to the list `w`, or 0, that an assignment replaces, of elements that
 * hold no heap word, or when that was the last, keeps the list in `*spare`, in the place of the
 * one it holds, whose memory may be too small. */
LT_INLINE void lt_keep_list(u64 *spare, u64 w) {
    if (w == 0) return;
    if (LT_LIKELY(lt_is_unique(w))) {
        u64 old = *spare;
        *spare = w;
        if (LT_UNLIKELY(old != 0)) lt_drop(old);
    } else {
        lt_drop(w);
    }
}

/* Releases the list that `*spare` holds, if it holds one. */
LT_INLINE void lt_free_spare(u64 *spare) {
    u64 w = *spare;
    *spare = 0;
    if (w != 0) lt_drop(w);
}

/* The list that a slot holds, which something else holds too, of elements of `size` bytes that
 * hold no heap word, copied into `*spare` when it holds a list with room for it, and otherwise by
 * the runtime, once `*spare` is released. A list that threads share is the runtime's to count. */
LT_INLINE u64 lt_copy_list(u64 slot, u64 *spare, u64 size) {
    u64 o = *(u64 *)slot, s = *spare;
    if (LT_UNLIKELY(s == 0 || (lt_header(o) & LT_SHARED_BIT) ||
                    lt_list_len(o) > lt_load(s + LT_LIST_CAP))) {
        lt_free_spare(spare);
        return stilt_rt_unique_list(slot);
    }
    u64 n = lt_list_len(o);
    if (size != 8 || n > 32) {
        __builtin_memcpy((void *)lt_list_data(s), (const void *)lt_list_data(o), n * size);
    } else {
        u64 *restrict to = (u64 *)lt_list_data(s);
        const u64 *restrict from = (const u64 *)lt_list_data(o);
#pragma clang loop vectorize_width(2) interleave_count(1)
        for (u64 i = 0; i < n; i++) to[i] = from[i];
    }
    lt_store(s + LT_LIST_LEN, n);
    u32 rc = *(u32 *)(o + LT_RC);
    if (rc != 0) *(u32 *)(o + LT_RC) = rc - 1;
    *(u64 *)slot = s;
    *spare = 0;
    return s;
}
