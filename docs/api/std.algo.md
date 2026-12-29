# `std.algo`

[Library index](README.md) · [Guide](../library/collections.md) · [Source](../../lib/std/algo.wky)

`import std.algo;`

## Functions

- [`@noalloc pub fn<T, C> void std_algo_sort_by(mut []T values, C order)`](../../lib/std/algo.wky#L354)
- [`@noalloc pub fn<T> void std_algo_sort(mut []T values)`](../../lib/std/algo.wky#L390)
- [`@noalloc pub fn<T, C> void std_algo_quicksort_by(mut []T values, C order)`](../../lib/std/algo.wky#L395)
- [`@noalloc pub fn<T> void std_algo_quicksort(mut []T values)`](../../lib/std/algo.wky#L407)
- [`@noalloc pub fn<T, C> void std_algo_heapsort_by(mut []T values, C order)`](../../lib/std/algo.wky#L412)
- [`@noalloc pub fn<T> void std_algo_heapsort(mut []T values)`](../../lib/std/algo.wky#L422)
- [`@noalloc pub fn<T, C> void std_algo_insertionsort_by(mut []T values, C order)`](../../lib/std/algo.wky#L427)
- [`@noalloc pub fn<T> void std_algo_insertionsort(mut []T values)`](../../lib/std/algo.wky#L437)
- [`pub fn<T, C> void std_algo_mergesort_by(mut []T values, C order)`](../../lib/std/algo.wky#L625)
- [`pub fn<T> void std_algo_mergesort(mut []T values)`](../../lib/std/algo.wky#L662)
- [`pub fn<T, C> i64 std_algo_lower_bound_by([]T values, T key, C order)`](../../lib/std/algo.wky#L666)
- [`pub fn<T> i64 std_algo_lower_bound([]T values, T key)`](../../lib/std/algo.wky#L676)
- [`@noalloc pub fn<T, C> bool std_algo_is_sorted_by([]T values, C order)`](../../lib/std/algo.wky#L684)
- [`@noalloc pub fn<T> bool std_algo_is_sorted([]T values)`](../../lib/std/algo.wky#L693)
- [`@noalloc pub fn<T, C> option<i64> std_algo_binary_search_by([]T values, T key, C order)`](../../lib/std/algo.wky#L698)
- [`@noalloc pub fn<T> option<i64> std_algo_binary_search([]T values, T key)`](../../lib/std/algo.wky#L707)
- [`@noalloc pub fn<T, C> result<i32, algo_err> std_algo_mergesort_with_scratch_by(mut []T values, mut []T scratch, C order)`](../../lib/std/algo.wky#L715)
- [`@noalloc pub fn<T> result<i32, algo_err> std_algo_mergesort_with_scratch(mut []T values, mut []T scratch)`](../../lib/std/algo.wky#L752)

## Types

- [`pub enum algo_err { scratch_too_small }`](../../lib/std/algo.wky#L680)
