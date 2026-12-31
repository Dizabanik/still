# still -- the Whisky compiler.
#
# Build:  cmake -B build -G Ninja && cmake --build build
# Test:   ctest --test-dir build --output-on-failure
#
# The classic Makefile stays for now; both drive the same sources. Ninja via
# CMake is the production path: true dependency-graph incrementality, no
# shell re-exec per rule, and CTest for parallel test driving.

cmake_minimum_required(VERSION 3.28)
file(STRINGS "${CMAKE_CURRENT_SOURCE_DIR}/VERSION" STILL_VERSION LIMIT_COUNT 1)
set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS "${CMAKE_CURRENT_SOURCE_DIR}/VERSION")
if(NOT STILL_VERSION MATCHES "^[0-9]+\\.[0-9]+\\.[0-9]+(-[0-9A-Za-z.-]+)?$")
    message(FATAL_ERROR "VERSION must contain a semantic version")
endif()
string(REGEX MATCH "^[0-9]+\\.[0-9]+\\.[0-9]+" STILL_CORE_VERSION "${STILL_VERSION}")
project(still VERSION "${STILL_CORE_VERSION}" LANGUAGES C CXX)
option(STILL_NATIVE_CPU "Optimize the compiler and embedded runtimes for this CPU" ON)
include(GNUInstallDirs)
include(CTest)
find_package(Python3 3.9 REQUIRED COMPONENTS Interpreter)
find_program(LLVM_CONFIG_EXECUTABLE NAMES llvm-config llvm-config-21 REQUIRED)
execute_process(COMMAND ${LLVM_CONFIG_EXECUTABLE} --version OUTPUT_VARIABLE LLVM_VERSION
    OUTPUT_STRIP_TRAILING_WHITESPACE COMMAND_ERROR_IS_FATAL ANY)
if(NOT LLVM_VERSION MATCHES "^21\\.")
    message(FATAL_ERROR "Whisky requires LLVM 21; ${LLVM_CONFIG_EXECUTABLE} reports ${LLVM_VERSION}. Put LLVM 21's bin directory first on PATH.")
endif()
if(NOT EXISTS "${CMAKE_CURRENT_SOURCE_DIR}/timbr/timbr.c")
    message(FATAL_ERROR "Missing timbr submodule. Run: git submodule update --init --recursive")
endif()
execute_process(COMMAND ${LLVM_CONFIG_EXECUTABLE} --bindir OUTPUT_VARIABLE LLVM_BINDIR
    OUTPUT_STRIP_TRAILING_WHITESPACE COMMAND_ERROR_IS_FATAL ANY)
execute_process(COMMAND ${LLVM_CONFIG_EXECUTABLE} --libdir OUTPUT_VARIABLE LLVM_LIBDIR
    OUTPUT_STRIP_TRAILING_WHITESPACE COMMAND_ERROR_IS_FATAL ANY)
set(RUNTIME_CPU_ARGS)
if(STILL_NATIVE_CPU)
    list(APPEND RUNTIME_CPU_ARGS --native)
endif()
set(IO_HEADER ${CMAKE_BINARY_DIR}/generated/wky_runtime_bc.h)
set(KAMA_U64_FAST_HEADER ${CMAKE_BINARY_DIR}/generated/wky_kama_u64_fast_bc.h)
set(STD_HEADER ${CMAKE_BINARY_DIR}/generated/wky_stdlib.h)
file(GLOB_RECURSE STD_EMBED_SOURCES RELATIVE ${CMAKE_SOURCE_DIR} CONFIGURE_DEPENDS
    lib/std/*.wky lib/core/*.wky lib/alloc/*.wky lib/collections/*.wky)
add_custom_command(OUTPUT ${STD_HEADER}
    COMMAND ${Python3_EXECUTABLE} ${CMAKE_SOURCE_DIR}/scripts/embed_whisky.py
        ${STD_HEADER} ${STD_EMBED_SOURCES}
    WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR}
    DEPENDS scripts/embed_whisky.py ${STD_EMBED_SOURCES}
    VERBATIM)
add_custom_command(OUTPUT ${IO_HEADER}
    COMMAND ${Python3_EXECUTABLE} ${CMAKE_SOURCE_DIR}/scripts/embed_runtime.py
        --clang ${LLVM_BINDIR}/clang --source ${CMAKE_SOURCE_DIR}/src/runtime/wky_runtime.c
        --output ${IO_HEADER} --symbol wky_runtime_bc ${RUNTIME_CPU_ARGS}
    DEPENDS src/runtime/wky_runtime.c scripts/embed_runtime.py
    VERBATIM)
add_custom_command(OUTPUT ${KAMA_U64_FAST_HEADER}
    COMMAND ${Python3_EXECUTABLE} ${CMAKE_SOURCE_DIR}/scripts/embed_runtime.py
        --clang ${LLVM_BINDIR}/clang --source ${CMAKE_SOURCE_DIR}/src/runtime/wky_kama_u64_map.c
        --output ${KAMA_U64_FAST_HEADER} --symbol wky_kama_u64_fast_bc
        --include ${CMAKE_SOURCE_DIR}/src/runtime
        --include ${CMAKE_SOURCE_DIR}/third_party/kama
        --define WKY_KAMA_FAST_BC=1 ${RUNTIME_CPU_ARGS}
    DEPENDS src/runtime/wky_kama_u64_map.c src/runtime/wky_kama_index_internal.h
            src/runtime/wky_kama_common.h third_party/kama/kama.h scripts/embed_runtime.py
    VERBATIM)

set(CMAKE_C_STANDARD 11)
set(CMAKE_C_STANDARD_REQUIRED ON)

if(NOT CMAKE_BUILD_TYPE)
	set(CMAKE_BUILD_TYPE Release)
endif()

# Keep native optimization for local work; distribution builds opt out.
set(STILL_CFLAGS -Wall -Wno-unused-parameter
	-funroll-loops -D_POSIX_C_SOURCE=200809L)
if(STILL_NATIVE_CPU)
    list(APPEND STILL_CFLAGS -march=native)
endif()
if(CMAKE_C_COMPILER_ID MATCHES "Clang")
	list(APPEND STILL_CFLAGS -Wno-unknown-warning-option)
endif()

execute_process(COMMAND ${LLVM_CONFIG_EXECUTABLE} --cflags
	OUTPUT_VARIABLE LLVM_CFLAGS OUTPUT_STRIP_TRAILING_WHITESPACE
	COMMAND_ERROR_IS_FATAL ANY)
separate_arguments(LLVM_CFLAGS NATIVE_COMMAND "${LLVM_CFLAGS}")

execute_process(COMMAND ${LLVM_CONFIG_EXECUTABLE} --ldflags --link-shared --libs --system-libs
	core executionengine analysis native passes coroutines bitwriter bitreader linker
	OUTPUT_VARIABLE LLVM_LIBS OUTPUT_STRIP_TRAILING_WHITESPACE
	COMMAND_ERROR_IS_FATAL ANY)
separate_arguments(LLVM_LIBS NATIVE_COMMAND "${LLVM_LIBS}")

# One explicit manifest is shared with Make; runtimes are not compiler sources.
set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS "${CMAKE_CURRENT_SOURCE_DIR}/src/sources.list")
file(STRINGS "${CMAKE_CURRENT_SOURCE_DIR}/src/sources.list" STILL_SRC REGEX "^[^#].*\\.c$")

add_executable(still
	${IO_HEADER}
	${KAMA_U64_FAST_HEADER}
	${STD_HEADER}
	${STILL_SRC}
	timbr/timbr.c)
target_include_directories(still PRIVATE ${CMAKE_BINARY_DIR}/generated include src timbr)
target_compile_definitions(still PRIVATE STILL_VERSION="${STILL_VERSION}")
target_compile_options(still PRIVATE ${STILL_CFLAGS} ${LLVM_CFLAGS}
	$<$<CONFIG:Release>:-O3>)
target_link_libraries(still PRIVATE ${LLVM_LIBS} m)
set_target_properties(still PROPERTIES BUILD_RPATH "${LLVM_LIBDIR}" INSTALL_RPATH "${LLVM_LIBDIR}")
install(TARGETS still RUNTIME DESTINATION ${CMAKE_INSTALL_BINDIR})

add_executable(wky
	wky/main.c
	wky/cli.c
	wky/project.c
	wky/exec.c)
target_include_directories(wky PRIVATE wky)
target_compile_definitions(wky PRIVATE WKY_VERSION="${STILL_VERSION}")
target_compile_options(wky PRIVATE -Wall -Wextra -Werror -D_POSIX_C_SOURCE=200809L
	$<$<CONFIG:Release>:-O2>)
set_target_properties(wky PROPERTIES C_STANDARD 11 C_STANDARD_REQUIRED ON)
add_dependencies(wky still)
install(TARGETS wky RUNTIME DESTINATION ${CMAKE_INSTALL_BINDIR})
add_library(wky_runtime STATIC src/runtime/wky_runtime.c)
target_include_directories(wky_runtime PRIVATE src/runtime)
set_target_properties(wky_runtime PROPERTIES POSITION_INDEPENDENT_CODE ON)
target_compile_options(wky_runtime PRIVATE -O2)
target_link_libraries(wky_runtime PUBLIC m)
install(TARGETS wky_runtime ARCHIVE DESTINATION ${CMAKE_INSTALL_LIBDIR})

set(WKY_COLLECTIONS_MANIFEST ${CMAKE_BINARY_DIR}/generated/wky_collections_manifest.json)
file(MAKE_DIRECTORY ${CMAKE_BINARY_DIR}/generated)
if(NOT EXISTS "${CMAKE_CURRENT_SOURCE_DIR}/third_party/kama/kama.h")
    message(FATAL_ERROR "Missing third_party/kama submodule. Run: git submodule update --init --recursive")
endif()
if(NOT EXISTS "${CMAKE_CURRENT_SOURCE_DIR}/third_party/abseil-cpp/absl/container/btree_map.h")
    message(FATAL_ERROR "Missing third_party/abseil-cpp submodule. Run: git submodule update --init --recursive")
endif()

# Neutral C11 allocator context shared by both Kama (C) and Abseil (C++) adapters.
add_library(wky_col_alloc STATIC src/runtime/wky_col_alloc.c src/runtime/wky_collection_index.c)
target_include_directories(wky_col_alloc PUBLIC src/runtime)
set_target_properties(wky_col_alloc PROPERTIES POSITION_INDEPENDENT_CODE ON C_STANDARD 11 C_STANDARD_REQUIRED ON)
target_compile_options(wky_col_alloc PRIVATE -Wall -Wextra -Werror -O2 -ffunction-sections -fdata-sections)

# Strict C11 POSIX confinement, streaming file I/O, bounded walk, and atomic replace shim.
add_library(wky_fs_posix STATIC src/runtime/wky_fs_posix.c)
target_include_directories(wky_fs_posix PUBLIC src/runtime)
set_target_properties(wky_fs_posix PROPERTIES POSITION_INDEPENDENT_CODE ON C_STANDARD 11 C_STANDARD_REQUIRED ON)
target_compile_options(wky_fs_posix PRIVATE -Wall -Wextra -Werror -O2 -ffunction-sections -fdata-sections)
if(STILL_NATIVE_CPU)
    target_compile_options(wky_fs_posix PRIVATE -march=native)
    target_compile_options(wky_col_alloc PRIVATE -march=native)
endif()

# Strict C11 POSIX clocks, OS entropy, env/cwd/pid, and posix_spawn process shim.
add_library(wky_sys_posix STATIC src/runtime/wky_sys_posix.c)
target_include_directories(wky_sys_posix PUBLIC src/runtime)
set_target_properties(wky_sys_posix PROPERTIES POSITION_INDEPENDENT_CODE ON C_STANDARD 11 C_STANDARD_REQUIRED ON)
target_compile_options(wky_sys_posix PRIVATE -Wall -Wextra -Werror -O2 -ffunction-sections -fdata-sections)
if(STILL_NATIVE_CPU)
    target_compile_options(wky_sys_posix PRIVATE -march=native)
endif()

# Strict C11 POSIX TCP/UDP socket shim with explicit timeouts and truncation reporting.
add_library(wky_net_posix STATIC src/runtime/wky_net_posix.c)
target_include_directories(wky_net_posix PUBLIC src/runtime)
set_target_properties(wky_net_posix PROPERTIES POSITION_INDEPENDENT_CODE ON C_STANDARD 11 C_STANDARD_REQUIRED ON)
target_compile_options(wky_net_posix PRIVATE -Wall -Wextra -Werror -O2 -ffunction-sections -fdata-sections)
if(STILL_NATIVE_CPU)
    target_compile_options(wky_net_posix PRIVATE -march=native)
endif()

# Strict C11 concurrency runtime archive (mutex, condvar, channel, sharded table, task scopes).
add_library(wky_concurrency STATIC src/runtime/wky_concurrency.c src/runtime/wky_floor.c)
target_include_directories(wky_concurrency PUBLIC src/runtime)
set_target_properties(wky_concurrency PROPERTIES POSITION_INDEPENDENT_CODE ON C_STANDARD 11 C_STANDARD_REQUIRED ON)
target_compile_options(wky_concurrency PRIVATE -Wall -Wextra -Werror -Wno-unused-parameter -O2 -ffunction-sections -fdata-sections)
if(STILL_NATIVE_CPU)
    target_compile_options(wky_concurrency PRIVATE -march=native)
endif()

# Kama C11 adapters — strictly compiled with the C compiler as independent archive members.
add_library(wky_kama STATIC
    src/runtime/wky_kama_index.c
    src/runtime/wky_kama_u64_map.c
    src/runtime/wky_kama_u64_set.c
    src/runtime/wky_kama_bytes_map.c
    src/runtime/wky_kama_bytes_set.c
    src/runtime/wky_kama_f64_map.c
    src/runtime/wky_kama_owned_map.c)
target_include_directories(wky_kama PRIVATE src/runtime third_party/kama)
target_include_directories(wky_kama INTERFACE src/runtime)
target_link_libraries(wky_kama PUBLIC wky_col_alloc)
set_target_properties(wky_kama PROPERTIES POSITION_INDEPENDENT_CODE ON C_STANDARD 11 C_STANDARD_REQUIRED ON)
target_compile_options(wky_kama PRIVATE -Wall -Wextra -Werror -O3 -ffunction-sections -fdata-sections)
if(STILL_NATIVE_CPU)
    target_compile_options(wky_kama PRIVATE -march=native)
endif()

# Abseil C++17 adapters — ONLY these .cc units use the C++ compiler, as independent archive members.
add_library(wky_absl STATIC
    src/runtime/wky_absl_index.cc
    src/runtime/wky_absl_btree_map.cc
    src/runtime/wky_absl_btree_set.cc
    src/runtime/wky_absl_inlined_vec.cc
    third_party/abseil-cpp/absl/container/internal/btree.cc
    third_party/abseil-cpp/absl/base/throw_delegate.cc
    third_party/abseil-cpp/absl/base/internal/raw_logging.cc)
target_include_directories(wky_absl PRIVATE src/runtime third_party/abseil-cpp)
target_include_directories(wky_absl INTERFACE src/runtime)
target_link_libraries(wky_absl PUBLIC wky_col_alloc)
set_target_properties(wky_absl PROPERTIES POSITION_INDEPENDENT_CODE ON CXX_STANDARD 17 CXX_STANDARD_REQUIRED ON)
target_compile_options(wky_absl PRIVATE -Wall -Wextra -Werror -O2 -DNDEBUG -fexceptions -ffunction-sections -fdata-sections)
if(STILL_NATIVE_CPU)
    target_compile_options(wky_absl PRIVATE -march=native)
endif()

install(TARGETS wky_col_alloc wky_fs_posix wky_sys_posix wky_net_posix wky_concurrency wky_kama wky_absl ARCHIVE DESTINATION ${CMAKE_INSTALL_LIBDIR})
file(RELATIVE_PATH WKY_COLLECTIONS_LIB_FROM_BIN "${CMAKE_INSTALL_FULL_BINDIR}" "${CMAKE_INSTALL_FULL_LIBDIR}")
target_compile_definitions(still PRIVATE
    WKY_COLLECTIONS_LIB_FROM_BIN="${WKY_COLLECTIONS_LIB_FROM_BIN}")
add_dependencies(still wky_kama wky_absl wky_concurrency wky_fs_posix wky_net_posix wky_sys_posix)

option(STILL_WITH_TORCH "Build optional LibTorch C ABI runtime library (wky_torch)" ON)
set(WKY_TORCH_AVAILABLE 0)
set(WKY_TORCH_LIB_DIR "")
if(STILL_WITH_TORCH)
    execute_process(
        COMMAND ${Python3_EXECUTABLE} -c "import torch; print(torch.utils.cmake_prefix_path)"
        OUTPUT_VARIABLE _WKY_PY_TORCH_PREFIX
        OUTPUT_STRIP_TRAILING_WHITESPACE
        ERROR_QUIET
        RESULT_VARIABLE _WKY_PY_TORCH_RC)
    if(_WKY_PY_TORCH_RC EQUAL 0 AND _WKY_PY_TORCH_PREFIX)
        list(PREPEND CMAKE_PREFIX_PATH "${_WKY_PY_TORCH_PREFIX}")
    endif()
    set(_WKY_TORCH_USABLE TRUE)
    if(CMAKE_SYSTEM_NAME STREQUAL "Linux")
        # A CUDA-enabled TorchConfig can issue FATAL_ERROR when its toolkit is
        # missing. Probe it in a separate configure so Torch remains optional.
        set(_WKY_TORCH_PROBE_ARGS)
        foreach(_var IN ITEMS CMAKE_PREFIX_PATH CMAKE_TOOLCHAIN_FILE
                CMAKE_C_COMPILER CMAKE_CXX_COMPILER CMAKE_CUDA_COMPILER
                CMAKE_FIND_ROOT_PATH CMAKE_MAKE_PROGRAM
                Torch_DIR Torch_ROOT CUDAToolkit_ROOT CUDA_TOOLKIT_ROOT_DIR)
            if(DEFINED ${_var})
                string(REPLACE ";" "\\;" _value "${${_var}}")
                list(APPEND _WKY_TORCH_PROBE_ARGS "-D${_var}=${_value}")
            endif()
        endforeach()
        execute_process(
            COMMAND "${CMAKE_COMMAND}" --fresh -G "${CMAKE_GENERATOR}"
                -S "${CMAKE_CURRENT_SOURCE_DIR}/cmake/probe-torch"
                -B "${CMAKE_BINARY_DIR}/CMakeFiles/torch-probe"
                ${_WKY_TORCH_PROBE_ARGS}
            RESULT_VARIABLE _WKY_TORCH_PROBE_RESULT
            OUTPUT_VARIABLE _WKY_TORCH_PROBE_OUTPUT
            ERROR_VARIABLE _WKY_TORCH_PROBE_ERROR)
        if(NOT _WKY_TORCH_PROBE_RESULT STREQUAL "0")
            set(_WKY_TORCH_USABLE FALSE)
            file(WRITE "${CMAKE_BINARY_DIR}/CMakeFiles/torch-probe.log"
                "${_WKY_TORCH_PROBE_OUTPUT}\n${_WKY_TORCH_PROBE_ERROR}")
            message(STATUS "LibTorch could not be configured; see CMakeFiles/torch-probe.log")
        endif()
    endif()
    if(_WKY_TORCH_USABLE)
        find_package(Torch CONFIG QUIET)
    endif()
    if(_WKY_TORCH_USABLE AND Torch_FOUND)
        add_library(wky_torch SHARED
            src/runtime/wky_torch.cc
            src/runtime/wky_torch_layers.cc
            src/runtime/wky_torch_ops.cc)
        target_include_directories(wky_torch PUBLIC src/runtime)
        target_include_directories(wky_torch SYSTEM PRIVATE ${TORCH_INCLUDE_DIRS})
        target_link_libraries(wky_torch PRIVATE ${TORCH_LIBRARIES})
        set_target_properties(wky_torch PROPERTIES
            CXX_STANDARD 17 CXX_STANDARD_REQUIRED ON
            POSITION_INDEPENDENT_CODE ON
            BUILD_RPATH "${TORCH_INSTALL_PREFIX}/lib"
            INSTALL_RPATH "${TORCH_INSTALL_PREFIX}/lib")
        target_compile_options(wky_torch PRIVATE -O2 -Wno-unused-parameter ${TORCH_CXX_FLAGS})
        install(TARGETS wky_torch LIBRARY DESTINATION ${CMAKE_INSTALL_LIBDIR})
        set(WKY_TORCH_AVAILABLE 1)
        set(WKY_TORCH_LIB_DIR "${CMAKE_BINARY_DIR}")
        message(STATUS "Whisky PyTorch integration enabled (LibTorch at ${TORCH_INSTALL_PREFIX})")
    else()
        message(STATUS "Building still without the optional wky_torch runtime")
    endif()
endif()
target_compile_definitions(still PRIVATE
    WKY_TORCH_AVAILABLE=${WKY_TORCH_AVAILABLE}
    WKY_TORCH_BUILD_DIR="${CMAKE_BINARY_DIR}")
file(WRITE ${WKY_COLLECTIONS_MANIFEST}
"{\n"
"  \"profile\": \"production\",\n"
"  \"hash_backend\": {\n"
"    \"name\": \"kama\",\n"
"    \"language\": \"C11\",\n"
"    \"revision\": \"e838e2a4a1b0ea20f98007fbae4b1a2e723ae97d\",\n"
"    \"license\": \"MIT\",\n"
"    \"adapter_contract\": \"wky_kama_adapter_v2\",\n"
"    \"containers\": [\"map_u64\", \"set_u64\", \"bytes_map\", \"bytes_set\", \"f64_map\", \"owned_map_u64\"],\n"
"    \"options\": {\n"
"      \"copy_keys\": 1,\n"
"      \"hash_policy\": \"full\",\n"
"      \"seed_policy\": \"explicit_deterministic\",\n"
"      \"concurrency\": \"external\"\n"
"    }\n"
"  },\n"
"  \"ordered_and_inline_backend\": {\n"
"    \"name\": \"abseil-cpp\",\n"
"    \"language\": \"C++17\",\n"
"    \"revision\": \"c8713eceb8a95713b52c067c735ef4dd8cdba460\",\n"
"    \"license\": \"Apache-2.0\",\n"
"    \"adapter_contract\": \"wky_absl_adapter_v1\",\n"
"    \"containers\": [\"ordered_map\", \"ordered_set\", \"small_vec\"],\n"
"    \"no_external_libabsl\": true,\n"
"    \"support_sources\": [\"btree.cc\", \"throw_delegate.cc\", \"raw_logging.cc\"],\n"
"    \"custom_allocator_forwarded\": true\n"
"  },\n"
"  \"native_whisky\": [\"deque\", \"pqueue\"]\n"
"}\n")
install(FILES ${WKY_COLLECTIONS_MANIFEST} DESTINATION ${CMAKE_INSTALL_DATADIR}/whisky/collections)

install(PROGRAMS scripts/import_c_header.py DESTINATION ${CMAKE_INSTALL_BINDIR} RENAME still-import-header)
install(FILES LICENSE NOTICE third_party/timbr.LICENSE DESTINATION ${CMAKE_INSTALL_DATADIR}/licenses/still)
install(FILES third_party/kama/LICENSE DESTINATION ${CMAKE_INSTALL_DATADIR}/licenses/still RENAME kama.LICENSE)
install(FILES third_party/abseil-cpp/LICENSE DESTINATION ${CMAKE_INSTALL_DATADIR}/licenses/still RENAME abseil.LICENSE)
install(FILES README.md INSTALL.md IMPLEMENTATION.md DESTINATION ${CMAKE_INSTALL_DOCDIR})
install(FILES
    lib/std/text.wky lib/std/fs.wky lib/std/fs_cap.wky lib/std/io.wky lib/std/path.wky
    lib/std/json.wky lib/std/math.wky
    lib/std/vec.wky lib/std/iter.wky lib/std/algo.wky lib/std/collection_key.wky lib/std/collection_index.wky
    lib/std/map.wky lib/std/set.wky lib/std/ordered_map.wky lib/std/ordered_set.wky
    lib/std/time.wky lib/std/random.wky lib/std/encoding.wky lib/std/os.wky
    lib/std/process.wky lib/std/log.wky lib/std/sync.wky lib/std/thread.wky
    lib/std/net.wky lib/std/http.wky
    DESTINATION ${CMAKE_INSTALL_DATADIR}/whisky/std)
install(FILES lib/std/simd/neon.wky lib/std/simd/avx2.wky lib/std/simd/avx512.wky
    DESTINATION ${CMAKE_INSTALL_DATADIR}/whisky/std/simd)
install(FILES lib/core/bits.wky lib/core/cursor.wky lib/core/fmt.wky lib/core/mem.wky
    lib/core/numeric.wky lib/core/proof.wky lib/core/testing.wky
    DESTINATION ${CMAKE_INSTALL_DATADIR}/whisky/core)
install(FILES lib/alloc/allocator.wky lib/alloc/arena.wky lib/alloc/fmt_alloc.wky lib/alloc/vec_buf.wky
    DESTINATION ${CMAKE_INSTALL_DATADIR}/whisky/alloc)
install(FILES
    lib/collections/contracts.wky
    lib/collections/map.wky
    lib/collections/set.wky
    lib/collections/ordered_map.wky
    lib/collections/ordered_set.wky
    lib/collections/small_vec.wky
    lib/collections/deque.wky
    lib/collections/pqueue.wky
    lib/collections/vec_in.wky
    DESTINATION ${CMAKE_INSTALL_DATADIR}/whisky/collections)

# Debug variant with runtime checks (bounds traps) -- mirrors `make debug`.
add_executable(still_debug EXCLUDE_FROM_ALL
	${IO_HEADER}
	${KAMA_U64_FAST_HEADER}
	${STD_HEADER}
	${STILL_SRC}
	timbr/timbr.c)
target_include_directories(still_debug PRIVATE ${CMAKE_BINARY_DIR}/generated include src timbr)
target_compile_options(still_debug PRIVATE ${STILL_CFLAGS} ${LLVM_CFLAGS} -g -O0)
target_compile_definitions(still_debug PRIVATE STILL_DEBUG=1 STILL_VERSION="${STILL_VERSION}")
target_compile_definitions(still_debug PRIVATE
    WKY_COLLECTIONS_LIB_FROM_BIN="${WKY_COLLECTIONS_LIB_FROM_BIN}")
add_dependencies(still_debug wky_kama wky_absl wky_concurrency wky_fs_posix wky_net_posix wky_sys_posix)
target_link_libraries(still_debug PRIVATE ${LLVM_LIBS} m)
set_target_properties(still_debug PROPERTIES BUILD_RPATH "${LLVM_LIBDIR}")

if(BUILD_TESTING)

# On macOS, Homebrew LLVM 21.1.5's ASan runtime hangs (SIGALRM/exit 142);
# Apple /usr/bin/clang (default CMAKE_C_COMPILER=/usr/bin/cc) works cleanly.
add_executable(compiler_arena_test tests/compiler/arena.c src/support/arena.c)
target_include_directories(compiler_arena_test PRIVATE include)
target_compile_options(compiler_arena_test PRIVATE -UNDEBUG -O2 -fsanitize=address,undefined -fno-omit-frame-pointer)
target_link_options(compiler_arena_test PRIVATE -fsanitize=address,undefined)
add_test(NAME compiler-arena COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_compiler_arena.py $<TARGET_FILE:compiler_arena_test>)
add_test(NAME structs-and-impls COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/audit_structs.py --still $<TARGET_FILE:still>
    --json ${CMAKE_BINARY_DIR}/struct-results.json)

add_executable(print_runtime_test tests/runtime/printing.c src/runtime/wky_runtime.c)
target_compile_options(print_runtime_test PRIVATE -UNDEBUG -O2 -fsanitize=address,undefined -fno-omit-frame-pointer)
target_link_options(print_runtime_test PRIVATE -fsanitize=address,undefined)
add_test(NAME print-runtime COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_print_runtime.py $<TARGET_FILE:print_runtime_test>)

add_executable(mir_core_test
    ${STD_HEADER}
    tests/mir/test_mir.c
    src/mir/mir_core.c
    src/mir/loop_candidates.c
    src/mir/mir_disjoint.c
    src/mir/mir_drop.c
    src/mir/mir_hash.c
    src/mir/mir_origins/liveness_and_env.c
    src/mir/mir_origins/transfer_block.c
    src/mir/mir_origins/origin_check.c
    src/mir/mir_ownership.c
    src/mir/mir_print.c
    src/mir/mir_range_opt.c
    src/mir/mir_verify/cleanup_and_bounds.c
    src/mir/mir_verify/borrow_and_module.c
    src/mir/mir_verify/simd_verify.c
    src/mir/mir_verify/tensor_verify.c
    src/verify/asm_gate/parse_disasm.c
    src/verify/asm_gate/ct_cfg_and_stack.c
    src/verify/asm_gate/asm_gate_run.c
    src/verify/concurrency_check/lock_hierarchy.c
    src/verify/concurrency_check/lockfree_and_waitfree.c
    src/verify/concurrency_check/sharded_verify.c
    src/verify/alethe/alethe_carcara.c
    src/verify/alethe/cpc_pin_and_cuts.c
    src/verify/alethe/bv_to_int_and_cpc.c
    src/verify/delta_expr/sorts_and_lexer.c
    src/verify/delta_expr/parser_and_typecheck.c
    src/verify/delta_expr/smt_and_definedness.c
    src/verify/holdout.c
    src/verify/mesi_meter.c
    src/driver/package.c
    ${STD_HEADER}
    src/driver/imports.c
    src/support/arena.c
    src/support/sha256.c)
target_include_directories(mir_core_test PRIVATE include src ${CMAKE_BINARY_DIR}/generated)
target_compile_options(mir_core_test PRIVATE -UNDEBUG -Wall -Wextra -Werror -Wno-unused-parameter -O2 -g -fsanitize=address,undefined -fno-omit-frame-pointer)
target_link_options(mir_core_test PRIVATE -fsanitize=address,undefined)
add_test(NAME mir-core COMMAND mir_core_test)
add_executable(vir_manifest_test
    tests/vir/test_vir_manifest.c
    src/verify/vir/vir_types_and_helpers.c
    src/verify/vir/vir_obligations.c
    src/verify/vir/vir_lower_func.c
    src/verify/vir/indep_arith_pred.c
    src/verify/vir/vir_extract_expected.c
    src/verify/vir/vir_manifest_and_verify.c
    src/verify/alethe/alethe_carcara.c
    src/verify/alethe/cpc_pin_and_cuts.c
    src/verify/alethe/bv_to_int_and_cpc.c
    src/verify/delta_expr/sorts_and_lexer.c
    src/verify/delta_expr/parser_and_typecheck.c
    src/verify/delta_expr/smt_and_definedness.c
    src/mir/mir_core.c
    src/mir/loop_candidates.c
    src/mir/mir_disjoint.c
    src/mir/mir_drop.c
    src/mir/mir_hash.c
    src/mir/mir_origins/liveness_and_env.c
    src/mir/mir_origins/transfer_block.c
    src/mir/mir_origins/origin_check.c
    src/mir/mir_ownership.c
    src/mir/mir_print.c
    src/mir/mir_range_opt.c
    src/mir/mir_verify/cleanup_and_bounds.c
    src/mir/mir_verify/borrow_and_module.c
    src/mir/mir_verify/simd_verify.c
    src/mir/mir_verify/tensor_verify.c
    src/verify/concurrency_check/lock_hierarchy.c
    src/verify/concurrency_check/lockfree_and_waitfree.c
    src/verify/concurrency_check/sharded_verify.c
    ${STD_HEADER}
    src/driver/imports.c
    src/support/arena.c
    src/support/sha256.c)
target_include_directories(vir_manifest_test PRIVATE include src ${CMAKE_BINARY_DIR}/generated)
target_compile_options(vir_manifest_test PRIVATE -UNDEBUG -Wall -Wextra -Werror -Wno-unused-parameter -O2 -g -fsanitize=address,undefined -fno-omit-frame-pointer)
target_link_options(vir_manifest_test PRIVATE -fsanitize=address,undefined)
add_test(NAME vir-manifest COMMAND vir_manifest_test)
add_test(NAME vir-phase2 COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_vir_phase2.py $<TARGET_FILE:still>)
add_test(NAME phase2-foundations COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_phase2_foundations.py $<TARGET_FILE:still>)
add_test(NAME phase3-workflow COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_phase3_workflow.py $<TARGET_FILE:still>)
add_test(NAME phase3-dx COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_phase3_dx.py $<TARGET_FILE:still>)
add_test(NAME mir-frontend COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_mir_frontend.py $<TARGET_FILE:still>)
add_test(NAME mir-codegen COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_mir_codegen.py $<TARGET_FILE:still>)
add_test(NAME mir-default COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_mir_default.py $<TARGET_FILE:still>)
add_test(NAME anti-gaming COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_anti_gaming.py $<TARGET_FILE:still>)
add_test(NAME phase2-gates COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_phase2.py $<TARGET_FILE:still>)
add_test(NAME part1-adversarial COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_part1_adversarial.py $<TARGET_FILE:still>)
add_test(NAME phase3-stack COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_phase3.py $<TARGET_FILE:still>)
add_test(NAME phase4-concurrency COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_phase4.py $<TARGET_FILE:still>)
add_test(NAME phase4-proofs COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_phase4_proofs.py $<TARGET_FILE:still>)
add_test(NAME phase5-release COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_phase5_release.py $<TARGET_FILE:still>)
add_test(NAME phase6-concurrency COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_phase6_concurrency.py $<TARGET_FILE:still>)
add_test(NAME pre-phase6-fixes COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_pre_phase6_fixes.py $<TARGET_FILE:still>)
add_test(NAME quantifiers-and-diag COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_quantifiers_and_diag.py $<TARGET_FILE:still>)
add_test(NAME phase7-stdlib COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_phase7_stdlib.py $<TARGET_FILE:still>)
add_test(NAME phase8-collections COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_phase8_collections.py $<TARGET_FILE:still>
    --manifest ${WKY_COLLECTIONS_MANIFEST})
add_test(NAME appendix-bc COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_appendix_bc.py $<TARGET_FILE:still>)
add_test(NAME phase9-io-fs-json COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_phase9_io_fs_json.py $<TARGET_FILE:still>)
add_test(NAME phase9-services COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_phase9_services.py $<TARGET_FILE:still>)
add_test(NAME phase10-net-sync-http COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_phase10_net_sync_http.py $<TARGET_FILE:still>)
add_test(NAME simd COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_simd.py $<TARGET_FILE:still>)
add_executable(kama_adapter_test
    tests/runtime/kama_adapter.c
    src/runtime/wky_col_alloc.c
    src/runtime/wky_kama_u64_map.c
    src/runtime/wky_kama_u64_set.c
    src/runtime/wky_kama_bytes_map.c
    src/runtime/wky_kama_bytes_set.c
    src/runtime/wky_kama_f64_map.c
    src/runtime/wky_kama_owned_map.c)
target_include_directories(kama_adapter_test PRIVATE src/runtime third_party/kama)
target_compile_options(kama_adapter_test PRIVATE -UNDEBUG -Wall -Wextra -Werror -O2 -g -fsanitize=address,undefined -fno-omit-frame-pointer)
target_link_options(kama_adapter_test PRIVATE -fsanitize=address,undefined)
add_test(NAME kama-adapter COMMAND kama_adapter_test)

add_executable(absl_adapter_test
    tests/runtime/absl_adapter.cc
    src/runtime/wky_col_alloc.c
    src/runtime/wky_absl_btree_map.cc
    src/runtime/wky_absl_btree_set.cc
    src/runtime/wky_absl_inlined_vec.cc
    third_party/abseil-cpp/absl/container/internal/btree.cc
    third_party/abseil-cpp/absl/base/throw_delegate.cc
    third_party/abseil-cpp/absl/base/internal/raw_logging.cc)
set_target_properties(absl_adapter_test PROPERTIES CXX_STANDARD 17 CXX_STANDARD_REQUIRED ON C_STANDARD 11 C_STANDARD_REQUIRED ON)
target_include_directories(absl_adapter_test PRIVATE src/runtime third_party/abseil-cpp)
target_compile_options(absl_adapter_test PRIVATE -UNDEBUG -Wall -Wextra -Werror -O2 -g -fsanitize=address,undefined -fno-omit-frame-pointer)
set_source_files_properties(tests/runtime/absl_adapter.cc src/runtime/wky_absl_btree_map.cc src/runtime/wky_absl_btree_set.cc src/runtime/wky_absl_inlined_vec.cc third_party/abseil-cpp/absl/base/throw_delegate.cc
    PROPERTIES COMPILE_OPTIONS "-fexceptions")
target_link_options(absl_adapter_test PRIVATE -fsanitize=address,undefined)
add_test(NAME absl-adapter COMMAND absl_adapter_test)
add_test(NAME trap-elision COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_trap_elision.py $<TARGET_FILE:still>)
add_test(NAME contract-soundness COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_contract_soundness.py $<TARGET_FILE:still>)
add_test(NAME latency-gate COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_latency_gate.py $<TARGET_FILE:still>)
add_test(NAME diagnostics COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_diagnostics.py $<TARGET_FILE:still>)
add_test(NAME check-mode COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_check_mode.py $<TARGET_FILE:still>)
add_test(NAME tooling COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_tooling.py $<TARGET_FILE:still>)
add_test(NAME imports COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_imports.py $<TARGET_FILE:still>)
add_test(NAME language-proposals COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_language_proposals.py $<TARGET_FILE:still>)
add_test(NAME slice-ranges COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_slice_ranges.py $<TARGET_FILE:still>)
add_test(NAME iterators COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_iterators.py $<TARGET_FILE:still>)
add_test(NAME i128 COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_i128.py $<TARGET_FILE:still>)
add_test(NAME branding COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_branding.py $<TARGET_FILE:still>)
add_test(NAME atomics-and-lockfree COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_atomics_and_lockfree.py $<TARGET_FILE:still>)
# Parse generated IR with the same LLVM version that emitted it. On macOS
# we still link with Apple Clang to use the system sanitizer runtimes.
set_tests_properties(phase4-concurrency phase6-concurrency atomics-and-lockfree
    PROPERTIES ENVIRONMENT "WKY_IR_CLANG=${LLVM_BINDIR}/clang")
add_test(NAME bmc-concurrent-queues COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/bmc_concurrent_queues.py)
add_test(NAME weak-memory-litmus COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_weak_memory_litmus.py $<TARGET_FILE:still>)
add_test(NAME optimization-report COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_optimization_report.py $<TARGET_FILE:still>)

# Layer 1: smoke test -- the compiler builds and compiles its own test suite
# entry point without crashing.
add_test(NAME smoke
	COMMAND ${CMAKE_SOURCE_DIR}/scripts/smoke.sh $<TARGET_FILE:still>)

# Both this runner and the optional lit adapter use scripts/test_support.py.
# No dependency on a particular vendored lit/Python installation.
add_test(NAME unit
	COMMAND ${Python3_EXECUTABLE} ${CMAKE_SOURCE_DIR}/scripts/test.py
		--still $<TARGET_FILE:still> --strict
		--json ${CMAKE_BINARY_DIR}/unit-results.json)
set(STILL_UNIT_TEST_TIMEOUT 600 CACHE STRING "Regression suite timeout in seconds; increase for CPU emulation")
# Neither the latency measurements nor the hundreds of short-lived native
# programs in the unit runner should compete with other suites for CPU.
set_tests_properties(latency-gate unit PROPERTIES RUN_SERIAL TRUE)
set_tests_properties(unit PROPERTIES TIMEOUT ${STILL_UNIT_TEST_TIMEOUT})

add_test(NAME harness
	COMMAND ${Python3_EXECUTABLE} -m unittest discover
		-s ${CMAKE_SOURCE_DIR}/scripts/harness_tests -v)
add_test(NAME c-struct-layout COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_c_struct_layout.py $<TARGET_FILE:still>)
add_test(NAME c-callbacks COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_c_callbacks.py $<TARGET_FILE:still>)
add_test(NAME source-layout COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_source_layout.py)
add_test(NAME reproducible-build COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_reproducible_build.py $<TARGET_FILE:still>)
add_test(NAME stdlib-section5 COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_stdlib_section5.py $<TARGET_FILE:still>)
add_test(NAME stdlib-collections COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_stdlib_collections.py $<TARGET_FILE:still>)
add_test(NAME errors-and-effects COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_errors_and_effects.py $<TARGET_FILE:still>)
# Mixed integer/bit-vector casts and quantified search invariants can exceed
# the interactive Z3 budget on shared runners. Keep the 60s process guard.
set_tests_properties(errors-and-effects language-proposals pre-phase6-fixes
    PROPERTIES ENVIRONMENT "WKY_Z3_TIMEOUT_SECONDS=40")
add_test(NAME lambdas COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_SOURCE_DIR}/scripts/test_lambdas.py $<TARGET_FILE:still>)
endif()

# Benchmarks build every language from source and verify output before timing.
add_custom_target(bench
	COMMAND ${Python3_EXECUTABLE} ${CMAKE_SOURCE_DIR}/scripts/bench.py
		--still $<TARGET_FILE:still>
	WORKING_DIRECTORY ${CMAKE_SOURCE_DIR}
	USES_TERMINAL
	DEPENDS still)

add_custom_target(bench-verify
	COMMAND ${Python3_EXECUTABLE} ${CMAKE_SOURCE_DIR}/scripts/bench.py
		--still $<TARGET_FILE:still> --quick --verify-only --sanitize-c
		--json ${CMAKE_BINARY_DIR}/benchmark-verification.json
	WORKING_DIRECTORY ${CMAKE_SOURCE_DIR}
	USES_TERMINAL
	DEPENDS still)

add_custom_target(bench-stdlib-verify
    COMMAND ${Python3_EXECUTABLE} ${CMAKE_SOURCE_DIR}/scripts/bench.py
        --still $<TARGET_FILE:still> --suite stdlib --quick --verify-only --sanitize-native
        --json ${CMAKE_BINARY_DIR}/stdlib-benchmark-verification.json
    WORKING_DIRECTORY ${CMAKE_SOURCE_DIR}
    USES_TERMINAL
    DEPENDS still)

add_custom_target(bench-memory
    COMMAND ${Python3_EXECUTABLE} ${CMAKE_SOURCE_DIR}/scripts/bench_memory.py
        --still $<TARGET_FILE:still> --json ${CMAKE_BINARY_DIR}/memory-benchmark.json
    WORKING_DIRECTORY ${CMAKE_SOURCE_DIR}
    USES_TERMINAL DEPENDS still)

add_custom_target(bench-owners
    COMMAND ${Python3_EXECUTABLE} ${CMAKE_SOURCE_DIR}/scripts/bench_owners.py
        --still $<TARGET_FILE:still> --json ${CMAKE_BINARY_DIR}/owners-benchmark.json
    WORKING_DIRECTORY ${CMAKE_SOURCE_DIR}
    USES_TERMINAL DEPENDS still)

add_custom_target(bench-owned-values
    COMMAND ${Python3_EXECUTABLE} ${CMAKE_SOURCE_DIR}/scripts/bench_owners.py
        --still $<TARGET_FILE:still> --workload owned_values --trials 64
        --json ${CMAKE_BINARY_DIR}/owned-values-benchmark.json
    WORKING_DIRECTORY ${CMAKE_SOURCE_DIR}
    USES_TERMINAL DEPENDS still)

add_custom_target(bench-subobjects
    COMMAND ${Python3_EXECUTABLE} ${CMAKE_SOURCE_DIR}/scripts/bench_memory.py
        --still $<TARGET_FILE:still> --workload subobject_walk
        --rounds 10000000 --json ${CMAKE_BINARY_DIR}/subobject-benchmark.json
    WORKING_DIRECTORY ${CMAKE_SOURCE_DIR}
    USES_TERMINAL DEPENDS still)

add_custom_target(bench-tools
    COMMAND ${Python3_EXECUTABLE} ${CMAKE_SOURCE_DIR}/scripts/bench_tools.py
        --still $<TARGET_FILE:still> --json ${CMAKE_BINARY_DIR}/compiler-tools-benchmark.json
    WORKING_DIRECTORY ${CMAKE_SOURCE_DIR}
    USES_TERMINAL DEPENDS still)

add_custom_target(bench-semantics
    COMMAND ${Python3_EXECUTABLE} ${CMAKE_SOURCE_DIR}/scripts/bench_semantics.py
        --still $<TARGET_FILE:still> --json ${CMAKE_BINARY_DIR}/semantics-benchmark.json
    WORKING_DIRECTORY ${CMAKE_SOURCE_DIR}
    USES_TERMINAL DEPENDS still)

add_custom_target(bench-semantics-verify
    COMMAND ${Python3_EXECUTABLE} ${CMAKE_SOURCE_DIR}/scripts/bench_semantics.py
        --still $<TARGET_FILE:still> --rounds 2048 --result-rounds 4096 --verify-only
        --json ${CMAKE_BINARY_DIR}/semantics-verification.json
    WORKING_DIRECTORY ${CMAKE_SOURCE_DIR}
    USES_TERMINAL DEPENDS still)

if(WKY_TORCH_AVAILABLE)
    add_test(NAME pytorch
        COMMAND ${Python3_EXECUTABLE} ${CMAKE_SOURCE_DIR}/scripts/test_pytorch.py
            --still $<TARGET_FILE:still>)
    set_tests_properties(pytorch PROPERTIES DEPENDS "still;wky_torch")
endif()

add_test(NAME math-fn-and-infer
    COMMAND ${Python3_EXECUTABLE} ${CMAKE_SOURCE_DIR}/scripts/test_math_fn_and_infer.py
        $<TARGET_FILE:still>)
set_tests_properties(math-fn-and-infer PROPERTIES DEPENDS still)

add_test(NAME wky-cli
    COMMAND ${Python3_EXECUTABLE} ${CMAKE_SOURCE_DIR}/scripts/test_wky_cli.py
        $<TARGET_FILE:wky> $<TARGET_FILE:still>)
set_tests_properties(wky-cli PROPERTIES DEPENDS "wky;still")

add_test(NAME lean-model
    COMMAND ${Python3_EXECUTABLE} ${CMAKE_SOURCE_DIR}/scripts/test_lean_model.py
        $<TARGET_FILE:still>)
set_tests_properties(lean-model PROPERTIES DEPENDS still)
