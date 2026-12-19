# Cooperative concurrency, coroutine promises, and OS-thread design

## Cooperative baseline

Whisky executes coroutines (`brew`) and bounded ring channels (`chan<T>`) on a
single OS thread. `chan<T>` transfers owning values FIFO with power-of-two
backing storage for the requested positive capacity, tracks closed state, and
destroys queued messages exactly once when the channel leaves scope.

## Coroutine promises and captures

- Each `brew { ... }` block allocates a managed coroutine handle sharing
  `WkyDescriptor` identity and generation checking with `owner<T>`.
- Handles are affine (move/cancel/release; never cloned).
- **Cancellation cleanup**: `cancel(h)` or scope exit runs cleanup at initial
  suspension (before the first `sip`), intermediate suspension points (after
  yielding via `drop`), and completed/final suspension. Locals held in the
  suspended frame and values already transferred to a channel are each
  destroyed once in LIFO order.
- Planned typed promise extension: parameterize handles by explicit yield and
  return types (`handle<Yield, Return>`) and require explicit capture lists for
  owning values moving into a suspended frame, keeping zero implicit heap
  promotion.

## OS-thread ownership handoff contract (prerequisite before shared mutable state)

Before exposing OS-thread spawning or shared mutable regions:

1. **Thread confinement (implemented today)**: Every `WkyDescriptor` is bound
   to its creating thread ID; dereferencing or dropping a managed handle on a
   foreign thread traps in the checked memory runtime.
2. **Ownership handoff**: Sending a value across an OS-thread channel transfers
   exclusive ownership (re-homing descriptor ownership only after proving zero
   active pins and zero retained sender aliases). Non-transferable types
   (raw pointers, stack views, active pins) are rejected statically.
3. **Cancellation and shutdown**: Sender/receiver cancellation wakes blocked
   waiters, closes the queue, and destroys every undelivered message exactly
   once before releasing channel metadata.
4. **Synchronization cost**: Keep cooperative `chan<T>` free of atomic or mutex
   overhead on the single-threaded baseline; add locking/atomics only on an
   explicitly typed cross-thread channel/region API.
