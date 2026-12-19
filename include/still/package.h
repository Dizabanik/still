#ifndef STILL_PACKAGE_H
#define STILL_PACKAGE_H

#include "still/arena.h"
#include <stddef.h>

typedef enum {
    WKY_PKG_BIN = 0,
    WKY_PKG_LIB,
    WKY_PKG_SPEC,
    WKY_PKG_IMPL
} WkyPkgKind;

typedef struct WkyPkgDep {
    const char *name;
    const char *path;
    int is_spec;
    struct WkyPkgDep *next;
} WkyPkgDep;

typedef struct WkyPackage {
    const char *name;
    const char *version;
    const char *entry;
    const char *spec_path;      /* required for impl packages under strict builds */
    WkyPkgKind kind;
    WkyPkgDep *deps;
    size_t dep_count;
    char manifest_hash_hex[65];
} WkyPackage;

/* Parse and validate a wky.toml manifest file. Returns 1 on success, 0 on
 * error (writing a concise diagnostic into err_buf). */
int wky_package_load(Arena *arena, const char *manifest_path, WkyPackage *out,
                     char *err_buf, size_t err_cap);

#endif
