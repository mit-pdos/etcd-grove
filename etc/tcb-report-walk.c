/* Fast native Expr constant walker for etc/tcb-report.lean.
 *
 * Compiled alongside etc/tcb-report.lean by etc/proof_roots.py:lean_script
 * when building the native executable; etc/tcb-report.lean keeps a pure Lean
 * fallback so `lake env lean --run etc/tcb-report.lean` continues to work.
 *
 * Uses per-thread reusable open-addressed hash tables with generation counters
 * (no memset between constants, no Lean heap allocations during traversal, no
 * refcount traffic on visited Exprs, leaf nodes skipped in the Expr table).
 */
#include <lean/lean.h>

extern void *calloc(size_t, size_t);
extern void *realloc(void *, size_t);
extern void *memset(void *, int, size_t);
extern uint8_t lean_name_eq(b_lean_obj_arg n1, b_lean_obj_arg n2);

static inline uint64_t tcb_ptr_hash(uintptr_t p) {
    uint64_t x = (uint64_t)p;
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ULL;
    x ^= x >> 33;
    return x;
}

static inline uint64_t tcb_name_hash(b_lean_obj_arg n) {
    if (lean_is_scalar(n) || lean_obj_tag(n) == 0) return 1723ULL;
    return lean_ctor_get_uint64(n, sizeof(void *) * 2);
}

typedef struct {
    uintptr_t key;
    uint32_t  gen;
} TcbExprSlot;

typedef struct {
    lean_object *key;
    uint64_t     hash;
    uint32_t     gen;
} TcbNameSlot;

typedef struct {
    TcbExprSlot *expr_tab;
    size_t       expr_cap;
    size_t       expr_cnt;

    TcbNameSlot *name_tab;
    size_t       name_cap;
    size_t       name_cnt;

    uint32_t     gen;

    lean_object **stack;
    size_t        stack_cap;

    lean_object **out;
    size_t        out_cap;
} TcbWalkBuf;

static __thread TcbWalkBuf g_tcb_buf = {0};

static void tcb_buf_init(TcbWalkBuf *b) {
    if (b->expr_cap == 0) {
        b->expr_cap = 1024;
        b->expr_tab = (TcbExprSlot *)calloc(b->expr_cap, sizeof(TcbExprSlot));
        b->name_cap = 256;
        b->name_tab = (TcbNameSlot *)calloc(b->name_cap, sizeof(TcbNameSlot));
        b->stack_cap = 1024;
        b->stack = (lean_object **)malloc(b->stack_cap * sizeof(lean_object *));
        b->out_cap = 256;
        b->out = (lean_object **)malloc(b->out_cap * sizeof(lean_object *));
        b->gen = 1;
    } else {
        b->gen++;
        if (b->gen == 0) {
            memset(b->expr_tab, 0, b->expr_cap * sizeof(TcbExprSlot));
            memset(b->name_tab, 0, b->name_cap * sizeof(TcbNameSlot));
            b->gen = 1;
        }
    }
    b->expr_cnt = 0;
    b->name_cnt = 0;
}

/* Keep resident per-thread memory bounded after walking an unusually huge proof term. */
static void tcb_buf_maybe_shrink(TcbWalkBuf *b) {
    if (b->expr_cap > (1u << 18)) {
        free(b->expr_tab);
        b->expr_cap = 1024;
        b->expr_tab = (TcbExprSlot *)calloc(b->expr_cap, sizeof(TcbExprSlot));
    }
    if (b->name_cap > (1u << 15)) {
        free(b->name_tab);
        b->name_cap = 256;
        b->name_tab = (TcbNameSlot *)calloc(b->name_cap, sizeof(TcbNameSlot));
    }
    if (b->stack_cap > (1u << 16)) {
        free(b->stack);
        b->stack_cap = 1024;
        b->stack = (lean_object **)malloc(b->stack_cap * sizeof(lean_object *));
    }
}

static void tcb_expr_grow(TcbWalkBuf *b) {
    size_t old_cap = b->expr_cap;
    TcbExprSlot *old_tab = b->expr_tab;
    size_t new_cap = old_cap * 2;
    TcbExprSlot *nt = (TcbExprSlot *)calloc(new_cap, sizeof(TcbExprSlot));
    size_t mask = new_cap - 1;
    uint32_t gen = b->gen;
    for (size_t i = 0; i < old_cap; i++) {
        if (old_tab[i].gen == gen) {
            uintptr_t k = old_tab[i].key;
            size_t idx = (size_t)tcb_ptr_hash(k) & mask;
            while (nt[idx].gen == gen) idx = (idx + 1) & mask;
            nt[idx].key = k;
            nt[idx].gen = gen;
        }
    }
    free(old_tab);
    b->expr_tab = nt;
    b->expr_cap = new_cap;
}

static inline int tcb_expr_insert(TcbWalkBuf *b, lean_object *e) {
    if ((b->expr_cnt + 1) * 10 >= b->expr_cap * 7) tcb_expr_grow(b);
    uintptr_t k = (uintptr_t)e;
    size_t mask = b->expr_cap - 1;
    size_t idx = (size_t)tcb_ptr_hash(k) & mask;
    uint32_t gen = b->gen;
    TcbExprSlot *tab = b->expr_tab;
    while (tab[idx].gen == gen) {
        if (tab[idx].key == k) return 0;
        idx = (idx + 1) & mask;
    }
    tab[idx].key = k;
    tab[idx].gen = gen;
    b->expr_cnt++;
    return 1;
}

static void tcb_name_grow(TcbWalkBuf *b) {
    size_t old_cap = b->name_cap;
    TcbNameSlot *old_tab = b->name_tab;
    size_t new_cap = old_cap * 2;
    TcbNameSlot *nt = (TcbNameSlot *)calloc(new_cap, sizeof(TcbNameSlot));
    size_t mask = new_cap - 1;
    uint32_t gen = b->gen;
    for (size_t i = 0; i < old_cap; i++) {
        if (old_tab[i].gen == gen) {
            uint64_t h = old_tab[i].hash;
            size_t idx = (size_t)h & mask;
            while (nt[idx].gen == gen) idx = (idx + 1) & mask;
            nt[idx].key = old_tab[i].key;
            nt[idx].hash = h;
            nt[idx].gen = gen;
        }
    }
    free(old_tab);
    b->name_tab = nt;
    b->name_cap = new_cap;
}

static inline void tcb_name_add(TcbWalkBuf *b, lean_object *n, size_t *out_len) {
    if ((b->name_cnt + 1) * 10 >= b->name_cap * 7) tcb_name_grow(b);
    uint64_t h = tcb_name_hash(n);
    size_t mask = b->name_cap - 1;
    size_t idx = (size_t)h & mask;
    uint32_t gen = b->gen;
    TcbNameSlot *tab = b->name_tab;
    while (tab[idx].gen == gen) {
        lean_object *existing = tab[idx].key;
        if (existing == n || (tab[idx].hash == h && lean_name_eq(existing, n))) return;
        idx = (idx + 1) & mask;
    }
    tab[idx].key = n;
    tab[idx].hash = h;
    tab[idx].gen = gen;
    b->name_cnt++;
    if (*out_len == b->out_cap) {
        b->out_cap *= 2;
        b->out = (lean_object **)realloc(b->out, b->out_cap * sizeof(lean_object *));
    }
    b->out[(*out_len)++] = n;
}

static inline void tcb_stack_push(TcbWalkBuf *b, size_t *sp, lean_object *e) {
    if (*sp == b->stack_cap) {
        b->stack_cap *= 2;
        b->stack = (lean_object **)realloc(b->stack, b->stack_cap * sizeof(lean_object *));
    }
    b->stack[(*sp)++] = e;
}

/* Pre-order DAG walk matching Lean.Expr.getUsedConstants, with optional raw .proj check. */
static void tcb_walk_expr(TcbWalkBuf *b, lean_object *e, size_t *out_len,
                          uint8_t check_proj, b_lean_obj_arg cls_name, uint64_t cls_hash,
                          b_lean_obj_arg proj_idx, uint8_t *has_raw_proj) {
    size_t sp = 0;
    for (;;) {
        unsigned tag = lean_obj_tag(e);
        if (tag == 4) { /* .const */
            tcb_name_add(b, lean_ctor_get(e, 0), out_len);
        } else if (tag > 3 && tag != 9 && tcb_expr_insert(b, e)) {
            switch (tag) {
                case 5: /* .app fn arg */
                    tcb_stack_push(b, &sp, lean_ctor_get(e, 1));
                    e = lean_ctor_get(e, 0);
                    continue;
                case 6: /* .lam */
                case 7: /* .forallE */
                    tcb_stack_push(b, &sp, lean_ctor_get(e, 2));
                    e = lean_ctor_get(e, 1);
                    continue;
                case 8: /* .letE */
                    tcb_stack_push(b, &sp, lean_ctor_get(e, 3));
                    tcb_stack_push(b, &sp, lean_ctor_get(e, 2));
                    e = lean_ctor_get(e, 1);
                    continue;
                case 10: /* .mdata */
                    e = lean_ctor_get(e, 1);
                    continue;
                case 11: { /* .proj typeName idx struct */
                    lean_object *tn = lean_ctor_get(e, 0);
                    if (check_proj && !*has_raw_proj) {
                        lean_object *idx_obj = lean_ctor_get(e, 1);
                        int idx_eq = (idx_obj == proj_idx) ||
                            (!lean_is_scalar(idx_obj) && !lean_is_scalar(proj_idx) &&
                             lean_nat_dec_eq(idx_obj, proj_idx));
                        if (idx_eq && (tn == cls_name ||
                            (tcb_name_hash(tn) == cls_hash && lean_name_eq(tn, cls_name)))) {
                            *has_raw_proj = 1;
                        }
                    }
                    tcb_name_add(b, tn, out_len);
                    e = lean_ctor_get(e, 2);
                    continue;
                }
                default:
                    break;
            }
        }
        if (sp == 0) break;
        e = b->stack[--sp];
    }
}

/* Walk `val?` (if present, first, so `out[0..valCount)` is exact pre-order `v.getUsedConstants`),
 * then `type` sharing the visited tables; returns `(ds, (hasRawProj, valCount))`. */
LEAN_EXPORT lean_object *tcb_collect_const(b_lean_obj_arg type, b_lean_obj_arg val_opt,
                                           uint8_t check_proj, b_lean_obj_arg cls_name,
                                           b_lean_obj_arg proj_idx) {
    TcbWalkBuf *b = &g_tcb_buf;
    tcb_buf_init(b);
    size_t out_len = 0;
    size_t val_count = 0;
    uint8_t has_raw_proj = 0;
    uint64_t cls_hash = check_proj ? tcb_name_hash(cls_name) : 0;

    if (!lean_is_scalar(val_opt) && lean_obj_tag(val_opt) == 1) {
        lean_object *v = lean_ctor_get(val_opt, 0);
        tcb_walk_expr(b, v, &out_len, check_proj, cls_name, cls_hash, proj_idx, &has_raw_proj);
        val_count = out_len;
    }
    tcb_walk_expr(b, (lean_object *)type, &out_len, check_proj, cls_name, cls_hash,
                  proj_idx, &has_raw_proj);

    lean_object *arr = lean_alloc_array(out_len, out_len);
    for (size_t i = 0; i < out_len; i++) {
        lean_object *n = b->out[i];
        lean_inc(n);
        lean_array_set_core(arr, i, n);
    }
    tcb_buf_maybe_shrink(b);

    lean_object *inner = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(inner, 0, lean_box(has_raw_proj));
    lean_ctor_set(inner, 1, lean_usize_to_nat(val_count));
    lean_object *res = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(res, 0, arr);
    lean_ctor_set(res, 1, inner);
    return res;
}

LEAN_EXPORT lean_object *tcb_expr_used_consts(b_lean_obj_arg e) {
    TcbWalkBuf *b = &g_tcb_buf;
    tcb_buf_init(b);
    size_t out_len = 0;
    uint8_t dummy = 0;
    tcb_walk_expr(b, (lean_object *)e, &out_len, 0, NULL, 0, NULL, &dummy);

    lean_object *arr = lean_alloc_array(out_len, out_len);
    for (size_t i = 0; i < out_len; i++) {
        lean_object *n = b->out[i];
        lean_inc(n);
        lean_array_set_core(arr, i, n);
    }
    tcb_buf_maybe_shrink(b);
    return arr;
}
