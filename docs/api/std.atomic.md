# `std.atomic`

[Library index](README.md) · [Guide](../concurrency/checks.md) · [Source](../../lib/std/atomic.wky)

`import std.atomic;`

## Types

- [`pub struct atomic_flag`](../../lib/std/atomic.wky#L7)
- [`@align(64) pub struct atomic_counter`](../../lib/std/atomic.wky#L65)
- [`pub struct atomic_ptr<T>`](../../lib/std/atomic.wky#L140)

## `impl atomic_flag`

- [`pub fn atomic_flag new()`](../../lib/std/atomic.wky#L12)
- [`pub fn bool test_and_set(self)`](../../lib/std/atomic.wky#L16)
- [`pub fn bool test_and_set_acquire(self)`](../../lib/std/atomic.wky#L20)
- [`pub fn bool test_and_set_acq_rel(self)`](../../lib/std/atomic.wky#L24)
- [`pub fn void clear(self)`](../../lib/std/atomic.wky#L28)
- [`pub fn void clear_release(self)`](../../lib/std/atomic.wky#L32)
- [`pub fn void clear_relaxed(self)`](../../lib/std/atomic.wky#L36)
- [`pub fn bool test(self)`](../../lib/std/atomic.wky#L40)
- [`pub fn bool test_acquire(self)`](../../lib/std/atomic.wky#L44)
- [`pub fn bool test_relaxed(self)`](../../lib/std/atomic.wky#L48)
- [`pub fn void wait(self, bool expected)`](../../lib/std/atomic.wky#L52)
- [`pub fn void notify_one(self)`](../../lib/std/atomic.wky#L56)
- [`pub fn void notify_all(self)`](../../lib/std/atomic.wky#L60)

## `impl atomic_counter`

- [`pub fn atomic_counter new(u64 initial)`](../../lib/std/atomic.wky#L71)
- [`pub fn u64 get(self)`](../../lib/std/atomic.wky#L75)
- [`pub fn u64 get_acquire(self)`](../../lib/std/atomic.wky#L79)
- [`pub fn u64 get_relaxed(self)`](../../lib/std/atomic.wky#L83)
- [`pub fn void set(self, u64 v)`](../../lib/std/atomic.wky#L87)
- [`pub fn void set_release(self, u64 v)`](../../lib/std/atomic.wky#L91)
- [`pub fn void set_relaxed(self, u64 v)`](../../lib/std/atomic.wky#L95)
- [`pub fn u64 inc(self)`](../../lib/std/atomic.wky#L99)
- [`pub fn u64 inc_relaxed(self)`](../../lib/std/atomic.wky#L103)
- [`pub fn u64 dec(self)`](../../lib/std/atomic.wky#L107)
- [`pub fn u64 add(self, u64 delta)`](../../lib/std/atomic.wky#L111)
- [`pub fn u64 add_relaxed(self, u64 delta)`](../../lib/std/atomic.wky#L115)
- [`pub fn u64 sub(self, u64 delta)`](../../lib/std/atomic.wky#L119)
- [`pub fn u64 fetch_max(self, u64 candidate)`](../../lib/std/atomic.wky#L123)
- [`pub fn u64 fetch_min(self, u64 candidate)`](../../lib/std/atomic.wky#L127)
- [`pub fn bool compare_exchange(self, mut u64 expected, u64 desired)`](../../lib/std/atomic.wky#L131)
- [`pub fn u64 reset(self)`](../../lib/std/atomic.wky#L135)

## `impl<T> atomic_ptr<T>`

- [`pub fn atomic_ptr<T> new(T* initial)`](../../lib/std/atomic.wky#L145)
- [`pub fn atomic_ptr<T> null_ptr()`](../../lib/std/atomic.wky#L149)
- [`pub fn T* load(self)`](../../lib/std/atomic.wky#L153)
- [`pub fn T* load_acquire(self)`](../../lib/std/atomic.wky#L157)
- [`pub fn void store(self, T* value)`](../../lib/std/atomic.wky#L161)
- [`pub fn void store_release(self, T* value)`](../../lib/std/atomic.wky#L165)
- [`pub fn T* exchange(self, T* value)`](../../lib/std/atomic.wky#L169)
- [`pub fn bool compare_exchange_strong(self, mut T* expected, T* desired)`](../../lib/std/atomic.wky#L173)
- [`pub fn bool compare_exchange_weak(self, mut T* expected, T* desired)`](../../lib/std/atomic.wky#L177)
- [`pub fn bool is_null(self)`](../../lib/std/atomic.wky#L181)

## Functions

- [`pub fn bool atomic_bit_set(atomic<u64> target, u64 bit)`](../../lib/std/atomic.wky#L186)
- [`pub fn bool atomic_bit_clear(atomic<u64> target, u64 bit)`](../../lib/std/atomic.wky#L192)
- [`pub fn bool atomic_bit_toggle(atomic<u64> target, u64 bit)`](../../lib/std/atomic.wky#L198)
- [`pub fn bool atomic_bit_test(atomic<u64> target, u64 bit)`](../../lib/std/atomic.wky#L204)
- [`pub fn void fence_acquire()`](../../lib/std/atomic.wky#L209)
- [`pub fn void fence_release()`](../../lib/std/atomic.wky#L210)
- [`pub fn void fence_acq_rel()`](../../lib/std/atomic.wky#L211)
- [`pub fn void fence_seq_cst()`](../../lib/std/atomic.wky#L212)
- [`pub fn bool is_bool_lock_free()`](../../lib/std/atomic.wky#L214)
- [`pub fn bool is_u8_lock_free()`](../../lib/std/atomic.wky#L215)
- [`pub fn bool is_u16_lock_free()`](../../lib/std/atomic.wky#L216)
- [`pub fn bool is_u32_lock_free()`](../../lib/std/atomic.wky#L217)
- [`pub fn bool is_u64_lock_free()`](../../lib/std/atomic.wky#L218)
- [`pub fn bool is_ptr_lock_free()`](../../lib/std/atomic.wky#L219)
