#include "still/mir.h"
#include "support/sha256.h"
#include <stdio.h>
#include <string.h>

void mir_hash_func(const MirModule *m, const MirFunc *fn, char out_hex[65]) {
    Arena tmp;
    arena_init(&tmp, 16384);
    uint32_t taint = mir_func_taint_mask(m, fn);
    uint32_t eff = mir_func_effect_mask(m, fn);
    char header[256];
    snprintf(header, sizeof(header), "wky_mir_fn v%u pkg=%s spec=%d taint=0x%x eff=0x%x\n",
             WKY_MIR_CHECKER_VERSION,
             m && m->package_name ? m->package_name : "",
             m ? m->is_spec_package : 0,
             taint, eff);
    char *body = mir_print_func(&tmp, fn);
    size_t hlen = strlen(header), blen = strlen(body);
    char *buf = arena_alloc(&tmp, hlen + blen + 1);
    memcpy(buf, header, hlen);
    memcpy(buf + hlen, body, blen + 1);
    still_sha256_hex((const unsigned char *)buf, hlen + blen, out_hex);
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
