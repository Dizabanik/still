# Classic build entry point; CMake/Ninja is the recommended development build.
.DEFAULT_GOAL := all
CC = clang
LD = $(CC)
BUILD_DIR ?= build
TARGET ?= still
NATIVE_CPU ?= 1
DEBUG ?= 0
VERSION := $(shell cat VERSION)
LLVM_CONFIG ?= llvm-config
LLVM_BINDIR := $(shell $(LLVM_CONFIG) --bindir)

ifeq ($(NATIVE_CPU),1)
CPU_FLAGS = -march=native
RUNTIME_CPU_FLAGS = --native
endif
ifeq ($(DEBUG),1)
OPT_FLAGS = -g -O0 -DSTILL_DEBUG=1
else
OPT_FLAGS = -g -O3
endif

CPPFLAGS += -D_POSIX_C_SOURCE=200809L -DSTILL_VERSION=\"$(VERSION)\" \
            -I$(BUILD_DIR) -Iinclude -Isrc -Itimbr
CFLAGS += $(OPT_FLAGS) -Wall -Wno-unused-parameter $(CPU_FLAGS) -funroll-loops \
          -std=c11 $(shell $(LLVM_CONFIG) --cflags) -MMD -MP
LDFLAGS += $(shell $(LLVM_CONFIG) --ldflags --link-shared --libs --system-libs \
             core executionengine analysis native passes coroutines bitwriter bitreader linker)

# Same manifest as CMake. Object paths mirror the source tree, so equal leaf
# names in different stages cannot collide. Runtime C files are embedded only.
SRCS := $(shell sed '/^\#/d; /^[[:space:]]*$$/d' src/sources.list) timbr/timbr.c
OBJS := $(patsubst %.c,$(BUILD_DIR)/%.o,$(SRCS))
DEPS := $(OBJS:.o=.d)
-include $(DEPS)

all: $(TARGET)

$(BUILD_DIR)/wky_runtime_bc.h: src/runtime/wky_runtime.c scripts/embed_runtime.py
	@mkdir -p $(@D)
	python3 scripts/embed_runtime.py --clang "$(LLVM_BINDIR)/clang" --source $< --output $@ --symbol wky_runtime_bc $(RUNTIME_CPU_FLAGS)

$(BUILD_DIR)/wky_memory_bc.h: src/runtime/wky_memory.c src/runtime/wky_memory.h scripts/embed_runtime.py
	@mkdir -p $(@D)
	python3 scripts/embed_runtime.py --clang "$(LLVM_BINDIR)/clang" --source $< --output $@ $(RUNTIME_CPU_FLAGS)

$(BUILD_DIR)/wky_memory_metrics_bc.h: src/runtime/wky_memory.c src/runtime/wky_memory.h scripts/embed_runtime.py
	@mkdir -p $(@D)
	python3 scripts/embed_runtime.py --clang "$(LLVM_BINDIR)/clang" --source $< --output $@ --symbol wky_memory_metrics_bc --metrics $(RUNTIME_CPU_FLAGS)

$(BUILD_DIR)/src/backend/program.o: $(BUILD_DIR)/wky_runtime_bc.h $(BUILD_DIR)/wky_memory_bc.h $(BUILD_DIR)/wky_memory_metrics_bc.h
$(OBJS): VERSION

$(TARGET): $(OBJS)
	$(LD) $(OBJS) -o $@ $(LDFLAGS)

$(BUILD_DIR)/%.o: %.c
	@mkdir -p $(@D)
	$(CC) $(CPPFLAGS) $(CFLAGS) -c $< -o $@

debug:
	$(MAKE) DEBUG=1 BUILD_DIR=build-debug TARGET=still_debug all

clean:
	$(RM) -r $(BUILD_DIR) $(TARGET)

.PHONY: all debug clean
