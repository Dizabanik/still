#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/holdout.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

typedef struct {
    char key[256];
    uint64_t window_start;
    uint32_t attempts;
    uint32_t corpus_epoch;
} HoldoutEntry;

static int sanitize_field(const char *s) {
    if (!s || !*s) return 0;
    for (; *s; ++s) {
        if (*s == '\t' || *s == '\n' || *s == '\r') return 0;
    }
    return 1;
}

WkyHoldoutStatus wky_holdout_check_and_record(const char *state_path,
                                              const char *repo,
                                              const char *boundary_id,
                                              uint64_t now_epoch_sec,
                                              uint64_t window_sec,
                                              uint32_t max_attempts,
                                              WkyHoldoutDecision *out,
                                              char *err_buf, size_t err_cap) {
    if (!state_path || !sanitize_field(repo) || !sanitize_field(boundary_id) ||
        window_sec == 0 || max_attempts == 0) {
        snprintf(err_buf, err_cap, "invalid holdout limiter arguments");
        return WKY_HOLDOUT_IO_ERROR;
    }
    char target_key[256];
    int kn = snprintf(target_key, sizeof(target_key), "%s::%s", repo, boundary_id);
    if (kn < 0 || (size_t)kn >= sizeof(target_key)) {
        snprintf(err_buf, err_cap, "holdout key too long");
        return WKY_HOLDOUT_IO_ERROR;
    }

    HoldoutEntry entries[256];
    uint32_t count = 0;
    FILE *rf = fopen(state_path, "r");
    if (rf) {
        char line[512];
        while (count < 256 && fgets(line, sizeof(line), rf)) {
            char *t1 = strchr(line, '\t');
            char *t2 = t1 ? strchr(t1 + 1, '\t') : NULL;
            char *t3 = t2 ? strchr(t2 + 1, '\t') : NULL;
            if (!t1 || !t2 || !t3) continue;
            *t1 = '\0';
            snprintf(entries[count].key, sizeof(entries[count].key), "%.255s", line);
            entries[count].window_start = strtoull(t1 + 1, NULL, 10);
            entries[count].attempts = (uint32_t)strtoul(t2 + 1, NULL, 10);
            entries[count].corpus_epoch = (uint32_t)strtoul(t3 + 1, NULL, 10);
            count++;
        }
        fclose(rf);
    }

    HoldoutEntry *ent = NULL;
    for (uint32_t i = 0; i < count; ++i) {
        if (!strcmp(entries[i].key, target_key)) { ent = &entries[i]; break; }
    }
    if (!ent) {
        if (count >= 256) {
            snprintf(err_buf, err_cap, "holdout state table full (max 256 boundaries)");
            return WKY_HOLDOUT_IO_ERROR;
        }
        ent = &entries[count++];
        memset(ent, 0, sizeof(*ent));
        snprintf(ent->key, sizeof(ent->key), "%s", target_key);
        ent->window_start = now_epoch_sec;
    }

    int rotated = 0;
    if (now_epoch_sec >= ent->window_start + window_sec) {
        ent->window_start = now_epoch_sec;
        ent->attempts = 0;
        ent->corpus_epoch++;
        rotated = 1;
    }

    WkyHoldoutStatus status = WKY_HOLDOUT_ALLOW;
    if (ent->attempts >= max_attempts) {
        status = WKY_HOLDOUT_RATE_LIMITED;
        ent->corpus_epoch++;
        rotated = 1;
    } else {
        ent->attempts++;
    }
    if (out) {
        out->attempts_in_window = ent->attempts;
        out->corpus_epoch = ent->corpus_epoch;
        out->rotated = rotated;
    }

    char tmp_path[1024];
    snprintf(tmp_path, sizeof(tmp_path), "%s.tmp.%ld", state_path, (long)getpid());
    FILE *wf = fopen(tmp_path, "w");
    if (!wf) {
        snprintf(err_buf, err_cap, "failed to write holdout state temp file");
        return WKY_HOLDOUT_IO_ERROR;
    }
    for (uint32_t i = 0; i < count; ++i) {
        fprintf(wf, "%s\t%llu\t%u\t%u\n",
                entries[i].key,
                (unsigned long long)entries[i].window_start,
                entries[i].attempts,
                entries[i].corpus_epoch);
    }
    if (fclose(wf) != 0 || rename(tmp_path, state_path) != 0) {
        unlink(tmp_path);
        snprintf(err_buf, err_cap, "failed to atomically persist holdout state");
        return WKY_HOLDOUT_IO_ERROR;
    }
    return status;
}
