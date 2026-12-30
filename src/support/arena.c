#include "still/arena.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stddef.h>

typedef struct ArenaBlock {
	void *buffer;
	struct ArenaBlock *next;
} ArenaBlock;

static void arena_block(Arena *a, size_t size) {
	ArenaBlock *block = malloc(sizeof(*block));
	void *buffer = malloc(size);
	if (!block || !buffer) { perror("Arena malloc failed"); exit(1); }
	block->buffer = buffer; block->next = a->blocks; a->blocks = block;
	a->buffer = buffer; a->size = size; a->offset = 0;
}

void arena_init(Arena *a, size_t size) {
	memset(a, 0, sizeof(*a));
	arena_block(a, size ? size : 4096);
}

void *arena_alloc(Arena *a, size_t size) {
	size_t alignment = _Alignof(max_align_t);
#if defined(__SIZEOF_INT128__)
	if (_Alignof(unsigned __int128) > alignment)
		alignment = _Alignof(unsigned __int128);
#endif
	if (size > SIZE_MAX - alignment) { fputs("still: allocation size overflow\n", stderr); exit(1); }
	uintptr_t cur = (uintptr_t)a->buffer + a->offset;
	size_t rem = (size_t)(cur % alignment);
	size_t padding = rem ? alignment - rem : 0;
	if (padding > a->size - a->offset || size > a->size - a->offset - padding) {
		size_t capacity = a->size <= SIZE_MAX / 2 ? a->size * 2 : a->size;
		if (capacity < size + alignment) capacity = size + alignment;
		arena_block(a, capacity);
		cur = (uintptr_t)a->buffer;
		rem = (size_t)(cur % alignment);
		padding = rem ? alignment - rem : 0;
	}
	a->offset += padding;
	void *ptr = &a->buffer[a->offset];
	a->offset += size;
	memset(ptr, 0, size); // Zero-init for safety
	return ptr;
}

char *arena_strdup(Arena *a, const char *str) {
	size_t len = strlen(str) + 1;
	char *copy = arena_alloc(a, len);
	memcpy(copy, str, len);
	return copy;
}

void arena_free(Arena *a) {
	for (ArenaBlock *block = a->blocks, *next; block; block = next) {
		next = block->next; free(block->buffer); free(block);
	}
	memset(a, 0, sizeof(*a));
}
