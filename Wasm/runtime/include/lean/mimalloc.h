/* The part of mimalloc that Lean's runtime uses. Wasm/runtime/mimalloc.cpp implements it. */
#pragma once
#include <stddef.h>

#define MI_SMALL_SIZE_MAX 1024

#ifdef __cplusplus
#include <memory>
template<class T> using mi_stl_allocator = std::allocator<T>;

extern "C" {
#endif

void * mi_malloc(size_t size);
void mi_free(void * object);
void mi_free_size(void * block, size_t size);

#ifdef __cplusplus
}
#endif
