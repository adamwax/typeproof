/* Replaces the toolchain's lean/config.h. */
#pragma once
#include <lean/version.h>

#define LEAN_IS_STAGE0 0

/* Has Lean allocate through the functions in our own lean/mimalloc.h. */
#define LEAN_MIMALLOC
