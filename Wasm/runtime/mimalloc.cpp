/*
Allocates Lean's objects. Nearly all of them are small and soon freed, so a freed block goes on a list
for its size, and the next object of that size takes it from there. Memory never moves from one list
to another. There is only one thread. Large blocks come from malloc.

Lean's runtime calls these functions by the names that they have in mimalloc, but none of mimalloc's
code is here. `lean_alloc_small_object_core` is adapted from src/runtime/mimalloc.cpp in Lean 4,
under the license in LICENSE:
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Author: Julia M. Himmel
*/
#include <cstdlib>
#include "runtime/alloc.h"

namespace {

struct free_block { free_block * next; };

constexpr size_t chunk_size = 64 * 1024;

free_block * free_blocks[MI_SMALL_SIZE_MAX / LEAN_OBJECT_SIZE_DELTA + 1];
char * unused = nullptr;
char * unused_end = nullptr;

bool is_small(size_t size) { return size != 0 && size <= MI_SMALL_SIZE_MAX; }

free_block * & list_for(size_t size) {
    return free_blocks[(size + LEAN_OBJECT_SIZE_DELTA - 1) / LEAN_OBJECT_SIZE_DELTA];
}

/* The first use of a block. */
[[gnu::noinline]] void * carve(size_t size) {
    size = lean_align(size, LEAN_OBJECT_SIZE_DELTA);
    if (static_cast<size_t>(unused_end - unused) < size) {
        char * chunk = static_cast<char *>(malloc(chunk_size));
        if (chunk == nullptr) return nullptr;
        unused = chunk;
        unused_end = chunk + chunk_size;
    }
    void * block = unused;
    unused += size;
    return block;
}

void * take(size_t size) {
    free_block * & list = list_for(size);
    free_block * block = list;
    if (LEAN_UNLIKELY(block == nullptr)) return carve(size);
    list = block->next;
    return block;
}

}

extern "C" {

__thread lean_runtime_tls lean_g_tls = {};

void lean_mi_theap_cache_init() {}

lean_object * lean_alloc_small_object_core(unsigned size) {
    lean_object * object = static_cast<lean_object *>(take(size));
    if (LEAN_UNLIKELY(object == nullptr)) lean_internal_panic_out_of_memory();
    object->m_cs_sz = size;
    return object;
}

void * mi_malloc(size_t size) {
    return is_small(size) ? take(size) : malloc(size);
}

void mi_free_size(void * block, size_t size) {
    if (!is_small(size)) return free(block);
    free_block * freed = static_cast<free_block *>(block);
    free_block * & list = list_for(size);
    freed->next = list;
    list = freed;
}

/* Lean only frees constructors and the like this way, and on 32 bits they still hold their size. */
void mi_free(void * object) {
    mi_free_size(object, static_cast<lean_object *>(object)->m_cs_sz);
}

}
