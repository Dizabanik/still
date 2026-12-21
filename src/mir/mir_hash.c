#include "still/mir.h"
#include "support/sha256.h"
#include <stdio.h>
#include <string.h>

void mir_hash_func(const MirModule *m, const MirFunc *fn, char out_hex[65]) {
    Arena tmp;
    arena_init(&tmp, 16384);
    uint32_t taint = mir_func_taint_mask(m, fn);
    uint32_t eff = mir_func_effect_mask(m, fn);
    char lsize_hash[65] = "none";
    if (m && fn && fn->assurance.logical_size_fn) {
        const MirFunc *lf = mir_find_func(m, fn->assurance.logical_size_fn);
        if (lf) {
            char *lbody = mir_print_func(&tmp, lf);
            still_sha256_hex((const unsigned char *)lbody, strlen(lbody), lsize_hash);
        } else {
            snprintf(lsize_hash, sizeof(lsize_hash), "missing");
        }
    }
    char header[512];
    snprintf(header, sizeof(header),
             "wky_mir_fn v%u cpc=%s pkg=%s spec=%d taint=0x%x eff=0x%x lsize=%s\n",
             WKY_MIR_CHECKER_VERSION,
             WKY_CPC_TREE_SHA256,
             m && m->package_name ? m->package_name : "",
             m ? m->is_spec_package : 0,
             taint, eff, lsize_hash);
    /* Include struct @inv(...) declarations so refined-type invariant changes
     * always invalidate dependent boundary hashes. */
    size_t hlen = strlen(header);
    char *body = mir_print_func(&tmp, fn);
    size_t blen = strlen(body);
    size_t inv_len = 0;
    if (m) {
        for (const MirStruct *s = m->structs; s; s = s->next) {
            if (s->inv_expr) inv_len += strlen(s->name) + strlen(s->inv_expr) + 16;
            if (s->align_bytes) inv_len += strlen(s->name) + 32;
        }
    }
    char *buf = arena_alloc(&tmp, hlen + blen + inv_len + 1);
    memcpy(buf, header, hlen);
    size_t pos = hlen;
    if (m && inv_len) {
        for (const MirStruct *s = m->structs; s; s = s->next) {
            if (s->inv_expr) {
                pos += (size_t)snprintf(buf + pos, inv_len + 1 - (pos - hlen),
                                        "struct %s @inv(%s)\n", s->name, s->inv_expr);
            }
            if (s->align_bytes) {
                pos += (size_t)snprintf(buf + pos, inv_len + 1 - (pos - hlen),
                                        "struct %s @align(%u)\n", s->name, s->align_bytes);
            }
        }
    }
    memcpy(buf + pos, body, blen + 1);
    still_sha256_hex((const unsigned char *)buf, pos + blen, out_hex);
    arena_free(&tmp);
}

void mir_hash_module(const MirModule *m, char out_hex[65]) {
    Arena tmp;
    arena_init(&tmp, 65536);
    /* Hash semantic module contents independent of checkout/temp filesystem path. */
    MirModule canon = *m;
    canon.name = "";
    char *text = mir_print_module(&tmp, &canon);
    still_sha256_hex((const unsigned char *)text, strlen(text), out_hex);
    arena_free(&tmp);
}
