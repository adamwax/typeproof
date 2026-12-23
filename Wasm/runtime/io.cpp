/*
Stands in for src/runtime/io.cpp in Lean 4, which needs libuv, threads, and a file system. The
functions on errors, references and tasks are adapted from it, under the license in LICENSE:
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Authors: Leonardo de Moura, Sebastian Ullrich

Functions for files, processes, and the environment are missing on purpose. A module that uses one
fails to link instead of failing in the browser.
*/
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <string>
#include <sys/random.h>
#include <unistd.h>
#include "runtime/io.h"
#include "runtime/object.h"

namespace lean {

extern "C" object * lean_io_error_to_string(object * error);
extern "C" object * lean_stream_of_handle(object * handle);

obj_res io_result_mk_error(char const * message) {
    return io_result_mk_error(lean_mk_io_user_error(mk_string(message)));
}

obj_res io_result_mk_error(std::string const & message) {
    return io_result_mk_error(message.c_str());
}

static void write_all(int descriptor, char const * bytes, size_t size) {
    while (size > 0) {
        ssize_t written = write(descriptor, bytes, size);
        if (written <= 0) return;
        bytes += written;
        size -= written;
    }
}

extern "C" LEAN_EXPORT void lean_io_result_show_error(b_obj_arg result) {
    object * error = io_result_get_error(result);
    inc(error);
    object * message = lean_io_error_to_string(error);
    std::string line = std::string("uncaught exception: ") + string_cstr(message) + "\n";
    write_all(STDERR_FILENO, line.data(), line.size());
    dec_ref(message);
}

static bool g_initializing = true;

extern "C" LEAN_EXPORT void lean_io_mark_end_initialization() {
    g_initializing = false;
}

extern "C" LEAN_EXPORT uint8_t lean_io_initializing() {
    return g_initializing;
}

// =======================================
// Standard streams. A handle holds its file descriptor.

static object * g_streams[3];

static int descriptor_of(b_obj_arg handle) {
    return static_cast<int>(reinterpret_cast<intptr_t>(lean_get_external_data(handle)));
}

static obj_res current(int descriptor) {
    inc(g_streams[descriptor]);
    return g_streams[descriptor];
}

static obj_res replace(int descriptor, obj_arg stream) {
    object * previous = g_streams[descriptor];
    g_streams[descriptor] = stream;
    return previous;
}

extern "C" LEAN_EXPORT obj_res lean_get_stdin() { return current(0); }
extern "C" LEAN_EXPORT obj_res lean_get_stdout() { return current(1); }
extern "C" LEAN_EXPORT obj_res lean_get_stderr() { return current(2); }
extern "C" LEAN_EXPORT obj_res lean_get_set_stdin(obj_arg stream) { return replace(0, stream); }
extern "C" LEAN_EXPORT obj_res lean_get_set_stdout(obj_arg stream) { return replace(1, stream); }
extern "C" LEAN_EXPORT obj_res lean_get_set_stderr(obj_arg stream) { return replace(2, stream); }

extern "C" LEAN_EXPORT uint8_t lean_io_prim_handle_is_tty(b_obj_arg) {
    return false;
}

extern "C" LEAN_EXPORT obj_res lean_io_prim_handle_flush(b_obj_arg) {
    return io_result_mk_ok(box(0));
}

extern "C" LEAN_EXPORT obj_res lean_io_prim_handle_read(b_obj_arg, usize) {
    return io_result_mk_ok(lean_alloc_sarray(1, 0, 0));
}

extern "C" LEAN_EXPORT obj_res lean_io_prim_handle_get_line(b_obj_arg) {
    return io_result_mk_ok(mk_string(""));
}

extern "C" LEAN_EXPORT obj_res lean_io_prim_handle_write(b_obj_arg handle, b_obj_arg bytes) {
    char const * start = reinterpret_cast<char const *>(lean_sarray_cptr(bytes));
    write_all(descriptor_of(handle), start, lean_sarray_size(bytes));
    return io_result_mk_ok(box(0));
}

extern "C" LEAN_EXPORT obj_res lean_io_prim_handle_put_str(b_obj_arg handle, b_obj_arg text) {
    write_all(descriptor_of(handle), string_cstr(text), lean_string_size(text) - 1);
    return io_result_mk_ok(box(0));
}

// =======================================
// Time and randomness

static uint64_t nanoseconds(clockid_t clock) {
    timespec now;
    clock_gettime(clock, &now);
    return static_cast<uint64_t>(now.tv_sec) * 1000000000 + now.tv_nsec;
}

extern "C" LEAN_EXPORT obj_res lean_io_mono_ms_now() {
    return lean_uint64_to_nat(nanoseconds(CLOCK_MONOTONIC) / 1000000);
}

extern "C" LEAN_EXPORT obj_res lean_io_mono_nanos_now() {
    return lean_uint64_to_nat(nanoseconds(CLOCK_MONOTONIC));
}

extern "C" LEAN_EXPORT obj_res lean_io_get_random_bytes(size_t size) {
    constexpr size_t most_at_once = 256;
    object * bytes = lean_alloc_sarray(1, size, size);
    for (size_t start = 0; start < size; start += most_at_once) {
        size_t count = std::min(size - start, most_at_once);
        if (getentropy(lean_sarray_cptr(bytes) + start, count) != 0) {
            dec_ref(bytes);
            return io_result_mk_error("no source of randomness");
        }
    }
    return io_result_mk_ok(bytes);
}

// =======================================
// References. There is one thread, so none of them needs atomic access.

extern "C" LEAN_EXPORT obj_res lean_st_mk_ref(obj_arg value) {
    object * ref = lean_alloc_small_object(sizeof(lean_ref_object));
    lean_set_st_header(ref, LeanRef, 0);
    lean_to_ref(ref)->m_value = value;
    return ref;
}

static object * value_of(b_obj_arg ref) {
    object * value = lean_to_ref(ref)->m_value;
    if (value == nullptr) lean_internal_panic("null reference read");
    return value;
}

extern "C" LEAN_EXPORT obj_res lean_st_ref_get(b_obj_arg ref) {
    object * value = value_of(ref);
    inc(value);
    return value;
}

extern "C" LEAN_EXPORT obj_res lean_st_ref_take(b_obj_arg ref) {
    object * value = value_of(ref);
    lean_to_ref(ref)->m_value = nullptr;
    return value;
}

extern "C" LEAN_EXPORT obj_res lean_st_ref_put(b_obj_arg ref, obj_arg value) {
    object * previous = lean_to_ref(ref)->m_value;
    lean_to_ref(ref)->m_value = value;
    if (previous != nullptr) dec(previous);
    return box(0);
}

extern "C" LEAN_EXPORT obj_res lean_st_ref_swap(b_obj_arg ref, obj_arg value) {
    object * previous = value_of(ref);
    lean_to_ref(ref)->m_value = value;
    return previous;
}

extern "C" LEAN_EXPORT uint8_t lean_st_ref_ptr_eq(b_obj_arg left, b_obj_arg right) {
    return lean_to_ref(left) == lean_to_ref(right);
}

// =======================================
// Tasks. Without threads the runtime finishes each one before it returns.

static obj_res run_action(obj_arg action, obj_arg) {
    return apply_1(action, io_mk_world());
}

static obj_res run_function(obj_arg function, obj_arg value) {
    return apply_2(function, value, io_mk_world());
}

static obj_res closure_over(void * function, obj_arg value) {
    object * closure = lean_alloc_closure(function, 2, 1);
    lean_closure_set(closure, 0, value);
    return closure;
}

extern "C" LEAN_EXPORT obj_res lean_io_as_task(obj_arg action, obj_arg priority) {
    object * closure = closure_over(reinterpret_cast<void *>(run_action), action);
    return lean_task_spawn_core(closure, lean_task_prio_of_nat(priority), true);
}

extern "C" LEAN_EXPORT obj_res lean_io_map_task(
        obj_arg function, obj_arg task, obj_arg priority, uint8 sync) {
    object * closure = closure_over(reinterpret_cast<void *>(run_function), function);
    return lean_task_map_core(closure, task, lean_task_prio_of_nat(priority), sync, true);
}

extern "C" LEAN_EXPORT obj_res lean_io_bind_task(
        obj_arg task, obj_arg function, obj_arg priority, uint8 sync) {
    object * closure = closure_over(reinterpret_cast<void *>(run_function), function);
    return lean_task_bind_core(task, closure, lean_task_prio_of_nat(priority), sync, true);
}

extern "C" LEAN_EXPORT uint8_t lean_io_check_canceled() {
    return lean_io_check_canceled_core();
}

extern "C" LEAN_EXPORT obj_res lean_io_cancel(b_obj_arg task) {
    lean_io_cancel_core(task);
    return box(0);
}

extern "C" LEAN_EXPORT uint8_t lean_io_get_task_state(b_obj_arg task) {
    return lean_io_get_task_state_core(task);
}

extern "C" LEAN_EXPORT obj_res lean_io_wait(obj_arg task) {
    return lean_task_get_own(task);
}

// =======================================

extern "C" LEAN_EXPORT obj_res lean_io_exit(uint8_t code) {
    exit(code);
}

extern "C" LEAN_EXPORT obj_res lean_runtime_mark_multi_threaded(obj_arg value) {
    return value;
}

extern "C" LEAN_EXPORT obj_res lean_runtime_mark_persistent(obj_arg value) {
    lean_mark_persistent(value);
    return value;
}

void initialize_io() {
    lean_external_class * handles =
        lean_register_external_class([](void *) {}, [](void *, b_obj_arg) {});
    for (intptr_t descriptor = 0; descriptor < 3; descriptor++) {
        object * handle = lean_alloc_external(handles, reinterpret_cast<void *>(descriptor));
        g_streams[descriptor] = lean_stream_of_handle(handle);
    }
}

}
