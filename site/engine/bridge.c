#include <lean/lean.h>
#include <string.h>

extern void lean_initialize_runtime_module(void);
extern void initialize_values(void);
extern lean_object *leanpact_web_diff(lean_object *);

// The engine only evaluates pure functions, so it starts neither the
// elaborator nor the task manager. The result stays valid until the next call.
const char *diff(const char *request) {
    static lean_object *result;
    if (result) {
        lean_dec(result);
    } else {
        lean_initialize_runtime_module();
        initialize_values();
    }
    result = leanpact_web_diff(lean_mk_string(request));
    return lean_string_cstr(result);
}

// The Emscripten runtime has no libuv. Lean's IO error formatter still
// references this symbol for negative errno codes.
const char *uv_strerror(int code) {
    return strerror(code < 0 ? -code : code);
}
