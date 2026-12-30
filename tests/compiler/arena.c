#include "still/arena.h"
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

int main(int argc, char **argv) {
    Arena arena={0};
    if (argc==2 && !strcmp(argv[1],"overflow")) {
        (void)arena_alloc(&arena,SIZE_MAX);
        return 7;
    }
    arena_init(&arena,17);
    char *name=arena_strdup(&arena,"a stable compiler declaration");
    unsigned char *blocks[8];
    const size_t bytes=2*1024*1024;
    for (unsigned i=0; i<8; ++i) {
        (void)arena_alloc(&arena,i+1); // Deliberately leave an unaligned cursor.
        blocks[i]=arena_alloc(&arena,bytes);
        assert((uintptr_t)blocks[i]%_Alignof(max_align_t)==0);
#if defined(__SIZEOF_INT128__)
        assert((uintptr_t)blocks[i]%_Alignof(unsigned __int128)==0);
#endif
        for (size_t j=0; j<bytes; ++j) assert(blocks[i][j]==0);
        memset(blocks[i],(int)i+1,bytes);
    }
    assert(!strcmp(name,"a stable compiler declaration"));
    for (unsigned i=0; i<8; ++i)
        for (size_t j=0; j<bytes; ++j) assert(blocks[i][j]==i+1);
    arena_free(&arena);
    arena_init(&arena,0);
    assert(*(unsigned char*)arena_alloc(&arena,1)==0);
    arena_free(&arena);
    puts("ok");
    return 0;
}
