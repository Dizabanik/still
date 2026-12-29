# `std.iter`

[Library index](README.md) · [Guide](../sequences/iterators.md) · [Source](../../lib/std/iter.wky)

`import std.iter;`

## Types

- [`pub interface iter { alias item; fn option<iter::item> next(self*); }`](../../lib/std/iter.wky#L17)
- [`pub interface bidi_iter { alias item; fn option<bidi_iter::item> next(self*); fn option<bidi_iter::item> prev(self*); }`](../../lib/std/iter.wky#L22)
- [`pub interface random_iter { alias item; fn option<random_iter::item> next(self*); fn option<random_iter::item> prev(self*); fn bool jump(self*, i64 offset); fn option<random_iter::item> at(self, i64 index); fn i64 remaining(self); }`](../../lib/std/iter.wky#L28)
- [`pub struct iter_hint { pub i64 min; pub option<i64> max; }`](../../lib/std/iter.wky#L37)
- [`pub struct slice_iter<T>`](../../lib/std/iter.wky#L44)
- [`pub struct slice_ref_iter<T>`](../../lib/std/iter.wky#L49)
- [`pub struct stride_iter<T>`](../../lib/std/iter.wky#L54)
- [`pub struct range_iter`](../../lib/std/iter.wky#L59)
- [`pub struct bytes_iter`](../../lib/std/iter.wky#L66)
- [`pub struct chars_iter`](../../lib/std/iter.wky#L71)
- [`pub struct rev_iter<I>`](../../lib/std/iter.wky#L76)
- [`pub struct rev_bidi_iter<I>`](../../lib/std/iter.wky#L80)
- [`pub struct skip_iter<I>`](../../lib/std/iter.wky#L84)
- [`pub struct take_iter<I>`](../../lib/std/iter.wky#L91)
- [`pub struct step_iter<I>`](../../lib/std/iter.wky#L97)
- [`pub struct step_fwd_iter<I>`](../../lib/std/iter.wky#L105)
- [`pub struct enumerate_iter<I>`](../../lib/std/iter.wky#L111)
- [`pub struct zip_iter<A, B>`](../../lib/std/iter.wky#L116)
- [`pub struct chain_iter<A, B>`](../../lib/std/iter.wky#L123)
- [`pub struct chunks_iter<T>`](../../lib/std/iter.wky#L133)
- [`pub struct windows_iter<T>`](../../lib/std/iter.wky#L140)

## Functions

- [`@inline pub fn bool iter_checked_pos(i64 pos, i64 len, i64 offset, mut i64 out)`](../../lib/std/iter.wky#L149)
- [`@inline pub fn i64 iter_count_for_step(i64 avail, i64 step)`](../../lib/std/iter.wky#L163)
- [`@inline pub fn<T> slice_iter<T> iter_slice([]T data) from(data)`](../../lib/std/iter.wky#L395)
- [`@inline pub fn<T> slice_iter<T> iter_vec(vec<T> values) from(values)`](../../lib/std/iter.wky#L400)
- [`@inline pub fn<T> slice_ref_iter<T> iter_slice_ref([]T data) from(data)`](../../lib/std/iter.wky#L551)
- [`@inline pub fn<T> slice_ref_iter<T> iter_vec_ref(vec<T> values) from(values)`](../../lib/std/iter.wky#L556)
- [`@inline pub fn<T> stride_iter<T> iter_stride(stride<T> data) from(data)`](../../lib/std/iter.wky#L684)
- [`@inline pub fn range_iter iter_range(i64 start, i64 end)`](../../lib/std/iter.wky#L890)
- [`@inline pub fn range_iter iter_range_inclusive(i64 start, i64 end)`](../../lib/std/iter.wky#L898)
- [`@inline pub fn range_iter iter_range_step(i64 start, i64 end, i64 step)`](../../lib/std/iter.wky#L906)
- [`@inline pub fn bytes_iter iter_bytes(str text) from(text)`](../../lib/std/iter.wky#L1069)
- [`@inline pub fn chars_iter iter_chars(str text) from(text)`](../../lib/std/iter.wky#L1244)
- [`@inline pub fn<I> rev_iter<I> iter_rev(I inner) from(inner)`](../../lib/std/iter.wky#L1339)
- [`@inline pub fn<I> rev_iter<I> iter_rev_take(take I inner) from(inner)`](../../lib/std/iter.wky#L1346)
- [`@inline pub fn<I> rev_bidi_iter<I> iter_rev_bidi(I inner) from(inner)`](../../lib/std/iter.wky#L1376)
- [`@inline pub fn<I> rev_bidi_iter<I> iter_rev_bidi_take(take I inner) from(inner)`](../../lib/std/iter.wky#L1383)
- [`@inline pub fn<I> skip_iter<I> iter_skip(I inner, i64 n) from(inner)`](../../lib/std/iter.wky#L1495)
- [`@inline pub fn<I> take_iter<I> iter_take(I inner, i64 n) from(inner)`](../../lib/std/iter.wky#L1608)
- [`@inline pub fn<I> step_iter<I> iter_step(I inner, i64 step) from(inner)`](../../lib/std/iter.wky#L1714)
- [`@inline pub fn<I> step_fwd_iter<I> iter_step_fwd(I inner, i64 step) from(inner)`](../../lib/std/iter.wky#L1747)
- [`@inline pub fn<I> enumerate_iter<I> iter_enumerate(I inner) from(inner)`](../../lib/std/iter.wky#L1824)
- [`@inline pub fn<A, B> zip_iter<A, B> iter_zip(A first, B second) from(first, second)`](../../lib/std/iter.wky#L1930)
- [`@inline pub fn<A, B> zip_iter<A, B> iter_zip_shortest(A first, B second) from(first, second)`](../../lib/std/iter.wky#L1938)
- [`@inline pub fn<A, B> chain_iter<A, B> iter_chain(A first, B second) from(first, second)`](../../lib/std/iter.wky#L2054)
- [`@inline pub fn<T> chunks_iter<T> iter_chunks([]T data, i64 size) from(data)`](../../lib/std/iter.wky#L2169)
- [`@inline pub fn<T> windows_iter<T> iter_windows([]T data, i64 width) from(data)`](../../lib/std/iter.wky#L2266)
- [`@inline pub fn<I> i64 iter_count(mut I it)`](../../lib/std/iter.wky#L2280)
- [`@inline pub fn<I> i64 iter_sum_i64(mut I it)`](../../lib/std/iter.wky#L2292)
- [`@inline pub fn<I> u64 iter_sum_u64(mut I it)`](../../lib/std/iter.wky#L2304)
- [`@inline pub fn<I> i128 iter_sum_i128(mut I it)`](../../lib/std/iter.wky#L2316)
- [`@inline pub fn<I> u128 iter_sum_u128(mut I it)`](../../lib/std/iter.wky#L2328)
- [`@inline pub fn<I> f64 iter_sum_f64(mut I it)`](../../lib/std/iter.wky#L2340)
- [`@inline pub fn<I> option<I::item> iter_min(mut I it) from(it)`](../../lib/std/iter.wky#L2352)
- [`@inline pub fn<I> option<I::item> iter_max(mut I it) from(it)`](../../lib/std/iter.wky#L2369)
- [`@inline pub fn<I> option<I::item> iter_first(mut I it) from(it)`](../../lib/std/iter.wky#L2386)
- [`@inline pub fn<I> option<I::item> iter_last(mut I it) from(it)`](../../lib/std/iter.wky#L2391)
- [`@inline pub fn<I> option<I::item> iter_nth(mut I it, i64 k) from(it)`](../../lib/std/iter.wky#L2408)
- [`@inline pub fn<I> bool iter_advance_by(mut I it, i64 k)`](../../lib/std/iter.wky#L2420)
- [`@inline pub fn<I> I iter_skip_fwd(I inner, i64 n) from(inner)`](../../lib/std/iter.wky#L2432)
- [`@inline pub fn<T, I> vec<T> iter_collect_vec(mut I it)`](../../lib/std/iter.wky#L2446)

## `impl<T> slice_iter<T> : random_iter`

- [`@inline pub fn option<T> next(self*)`](../../lib/std/iter.wky#L189)
- [`@inline pub fn option<T> prev(self*)`](../../lib/std/iter.wky#L200)
- [`@inline pub fn bool jump(self*, i64 offset)`](../../lib/std/iter.wky#L211)
- [`@inline pub fn option<T> at(self, i64 index)`](../../lib/std/iter.wky#L219)
- [`@inline pub fn i64 remaining(self)`](../../lib/std/iter.wky#L225)

## `impl<T> slice_iter<T>`

- [`@inline pub fn option<ref<T>> next_ref(self*) from(self)`](../../lib/std/iter.wky#L233)
- [`@inline pub fn option<ref<T>> prev_ref(self*) from(self)`](../../lib/std/iter.wky#L243)
- [`@inline pub fn option<ref<T>> at_ref(self, i64 index) from(self)`](../../lib/std/iter.wky#L253)
- [`@inline pub fn bool seek(self*, i64 index)`](../../lib/std/iter.wky#L259)
- [`@inline pub fn option<T> peek(self)`](../../lib/std/iter.wky#L266)
- [`@inline pub fn option<T> peek_prev(self)`](../../lib/std/iter.wky#L269)
- [`@inline pub fn i64 pos(self)`](../../lib/std/iter.wky#L275)
- [`@inline pub fn i64 len(self)`](../../lib/std/iter.wky#L278)
- [`@inline pub fn bool is_empty(self)`](../../lib/std/iter.wky#L281)
- [`@inline pub fn iter_hint size_hint(self)`](../../lib/std/iter.wky#L284)
- [`@inline pub fn void reset(self*)`](../../lib/std/iter.wky#L290)
- [`@inline pub fn void to_end(self*)`](../../lib/std/iter.wky#L293)
- [`@inline pub fn bool advance_by(self*, i64 k)`](../../lib/std/iter.wky#L296)
- [`@inline pub fn option<T> nth(self*, i64 k)`](../../lib/std/iter.wky#L302)
- [`@inline pub fn option<T> first(self)`](../../lib/std/iter.wky#L314)
- [`@inline pub fn option<T> last(self)`](../../lib/std/iter.wky#L317)
- [`@inline pub fn i64 count(self)`](../../lib/std/iter.wky#L323)
- [`@inline pub fn []T as_slice(self) from(self)`](../../lib/std/iter.wky#L326)
- [`@inline pub fn slice_iter<T> skip(self, i64 n) from(self)`](../../lib/std/iter.wky#L330)
- [`@inline pub fn slice_iter<T> take(self, i64 n) from(self)`](../../lib/std/iter.wky#L338)
- [`@inline pub fn stride_iter<T> step_by(self, i64 step) from(self)`](../../lib/std/iter.wky#L346)
- [`@inline pub fn rev_iter<slice_iter<T>> rev(self) from(self)`](../../lib/std/iter.wky#L352)
- [`@inline pub fn enumerate_iter<slice_iter<T>> enumerate(self) from(self)`](../../lib/std/iter.wky#L357)
- [`@inline pub fn chunks_iter<T> chunks(self, i64 size) from(self)`](../../lib/std/iter.wky#L362)
- [`@inline pub fn windows_iter<T> windows(self, i64 width) from(self)`](../../lib/std/iter.wky#L367)
- [`@inline pub fn option<vec<T>> try_collect_vec(self)`](../../lib/std/iter.wky#L372)
- [`@inline pub fn vec<T> collect_vec(self)`](../../lib/std/iter.wky#L383)

## `impl<T> slice_ref_iter<T> : random_iter`

- [`@inline pub fn option<ref<T>> next(self*) from(self)`](../../lib/std/iter.wky#L410)
- [`@inline pub fn option<ref<T>> prev(self*) from(self)`](../../lib/std/iter.wky#L418)
- [`@inline pub fn bool jump(self*, i64 offset)`](../../lib/std/iter.wky#L427)
- [`@inline pub fn option<ref<T>> at(self, i64 index) from(self)`](../../lib/std/iter.wky#L435)
- [`@inline pub fn i64 remaining(self)`](../../lib/std/iter.wky#L441)

## `impl<T> slice_ref_iter<T>`

- [`@inline pub fn bool seek(self*, i64 index)`](../../lib/std/iter.wky#L448)
- [`@inline pub fn option<ref<T>> peek(self) from(self)`](../../lib/std/iter.wky#L455)
- [`@inline pub fn option<ref<T>> peek_prev(self) from(self)`](../../lib/std/iter.wky#L461)
- [`@inline pub fn i64 pos(self)`](../../lib/std/iter.wky#L467)
- [`@inline pub fn i64 len(self)`](../../lib/std/iter.wky#L470)
- [`@inline pub fn bool is_empty(self)`](../../lib/std/iter.wky#L473)
- [`@inline pub fn iter_hint size_hint(self)`](../../lib/std/iter.wky#L476)
- [`@inline pub fn void reset(self*)`](../../lib/std/iter.wky#L482)
- [`@inline pub fn void to_end(self*)`](../../lib/std/iter.wky#L485)
- [`@inline pub fn option<ref<T>> nth(self*, i64 k) from(self)`](../../lib/std/iter.wky#L488)
- [`@inline pub fn bool advance_by(self*, i64 k)`](../../lib/std/iter.wky#L497)
- [`@inline pub fn option<ref<T>> first(self) from(self)`](../../lib/std/iter.wky#L503)
- [`@inline pub fn option<ref<T>> last(self) from(self)`](../../lib/std/iter.wky#L509)
- [`@inline pub fn i64 count(self)`](../../lib/std/iter.wky#L515)
- [`@inline pub fn slice_ref_iter<T> skip(self, i64 n) from(self)`](../../lib/std/iter.wky#L520)
- [`@inline pub fn slice_ref_iter<T> take(self, i64 n) from(self)`](../../lib/std/iter.wky#L527)
- [`@inline pub fn step_iter<slice_ref_iter<T>> step_by(self, i64 step) from(self)`](../../lib/std/iter.wky#L535)
- [`@inline pub fn rev_iter<slice_ref_iter<T>> rev(self) from(self)`](../../lib/std/iter.wky#L540)
- [`@inline pub fn enumerate_iter<slice_ref_iter<T>> enumerate(self) from(self)`](../../lib/std/iter.wky#L545)

## `impl<T> stride_iter<T> : random_iter`

- [`@inline pub fn option<T> next(self*)`](../../lib/std/iter.wky#L566)
- [`@inline pub fn option<T> prev(self*)`](../../lib/std/iter.wky#L574)
- [`@inline pub fn bool jump(self*, i64 offset)`](../../lib/std/iter.wky#L582)
- [`@inline pub fn option<T> at(self, i64 index)`](../../lib/std/iter.wky#L590)
- [`@inline pub fn i64 remaining(self)`](../../lib/std/iter.wky#L596)

## `impl<T> stride_iter<T>`

- [`@inline pub fn bool seek(self*, i64 index)`](../../lib/std/iter.wky#L604)
- [`@inline pub fn option<T> peek(self)`](../../lib/std/iter.wky#L611)
- [`@inline pub fn option<T> peek_prev(self)`](../../lib/std/iter.wky#L614)
- [`@inline pub fn i64 pos(self)`](../../lib/std/iter.wky#L620)
- [`@inline pub fn i64 len(self)`](../../lib/std/iter.wky#L623)
- [`@inline pub fn bool is_empty(self)`](../../lib/std/iter.wky#L626)
- [`@inline pub fn iter_hint size_hint(self)`](../../lib/std/iter.wky#L629)
- [`@inline pub fn void reset(self*)`](../../lib/std/iter.wky#L635)
- [`@inline pub fn void to_end(self*)`](../../lib/std/iter.wky#L638)
- [`@inline pub fn bool advance_by(self*, i64 k)`](../../lib/std/iter.wky#L641)
- [`@inline pub fn option<T> nth(self*, i64 k)`](../../lib/std/iter.wky#L647)
- [`@inline pub fn option<T> first(self)`](../../lib/std/iter.wky#L656)
- [`@inline pub fn option<T> last(self)`](../../lib/std/iter.wky#L659)
- [`@inline pub fn i64 count(self)`](../../lib/std/iter.wky#L665)
- [`@inline pub fn skip_iter<stride_iter<T>> skip(self, i64 n) from(self)`](../../lib/std/iter.wky#L668)
- [`@inline pub fn take_iter<stride_iter<T>> take(self, i64 n) from(self)`](../../lib/std/iter.wky#L671)
- [`@inline pub fn step_iter<stride_iter<T>> step_by(self, i64 step) from(self)`](../../lib/std/iter.wky#L674)
- [`@inline pub fn rev_iter<stride_iter<T>> rev(self) from(self)`](../../lib/std/iter.wky#L677)
- [`@inline pub fn enumerate_iter<stride_iter<T>> enumerate(self) from(self)`](../../lib/std/iter.wky#L680)

## `impl range_iter : random_iter`

- [`@inline pub fn option<i64> next(self*)`](../../lib/std/iter.wky#L694)
- [`@inline pub fn option<i64> prev(self*)`](../../lib/std/iter.wky#L702)
- [`@inline pub fn bool jump(self*, i64 offset)`](../../lib/std/iter.wky#L710)
- [`@inline pub fn option<i64> at(self, i64 index)`](../../lib/std/iter.wky#L718)
- [`@inline pub fn i64 remaining(self)`](../../lib/std/iter.wky#L724)

## `impl range_iter`

- [`@inline pub fn bool seek(self*, i64 index)`](../../lib/std/iter.wky#L732)
- [`@inline pub fn option<i64> peek(self)`](../../lib/std/iter.wky#L739)
- [`@inline pub fn option<i64> peek_prev(self)`](../../lib/std/iter.wky#L742)
- [`@inline pub fn i64 pos(self)`](../../lib/std/iter.wky#L748)
- [`@inline pub fn i64 len(self)`](../../lib/std/iter.wky#L751)
- [`@inline pub fn bool is_empty(self)`](../../lib/std/iter.wky#L754)
- [`@inline pub fn iter_hint size_hint(self)`](../../lib/std/iter.wky#L757)
- [`@inline pub fn void reset(self*)`](../../lib/std/iter.wky#L763)
- [`@inline pub fn void to_end(self*)`](../../lib/std/iter.wky#L766)
- [`@inline pub fn bool advance_by(self*, i64 k)`](../../lib/std/iter.wky#L769)
- [`@inline pub fn option<i64> nth(self*, i64 k)`](../../lib/std/iter.wky#L775)
- [`@inline pub fn option<i64> first(self)`](../../lib/std/iter.wky#L784)
- [`@inline pub fn option<i64> last(self)`](../../lib/std/iter.wky#L787)
- [`@inline pub fn i64 count(self)`](../../lib/std/iter.wky#L793)
- [`@inline pub fn i64 sum(self)`](../../lib/std/iter.wky#L796)
- [`@inline pub fn option<i64> min(self)`](../../lib/std/iter.wky#L816)
- [`@inline pub fn option<i64> max(self)`](../../lib/std/iter.wky#L824)
- [`@inline pub fn range_iter skip(self, i64 n)`](../../lib/std/iter.wky#L832)
- [`@inline pub fn range_iter take(self, i64 n)`](../../lib/std/iter.wky#L840)
- [`@inline pub fn range_iter step_by(self, i64 k)`](../../lib/std/iter.wky#L848)
- [`@inline pub fn range_iter rev(self)`](../../lib/std/iter.wky#L856)
- [`@inline pub fn enumerate_iter<range_iter> enumerate(self) from(self)`](../../lib/std/iter.wky#L864)
- [`@inline pub fn option<vec<i64>> try_collect_vec(self)`](../../lib/std/iter.wky#L867)
- [`@inline pub fn vec<i64> collect_vec(self)`](../../lib/std/iter.wky#L878)

## `impl bytes_iter : random_iter`

- [`@inline pub fn option<u8> next(self*)`](../../lib/std/iter.wky#L932)
- [`@inline pub fn option<u8> prev(self*)`](../../lib/std/iter.wky#L943)
- [`@inline pub fn bool jump(self*, i64 offset)`](../../lib/std/iter.wky#L954)
- [`@inline pub fn option<u8> at(self, i64 index)`](../../lib/std/iter.wky#L962)
- [`@inline pub fn i64 remaining(self)`](../../lib/std/iter.wky#L968)

## `impl bytes_iter`

- [`@inline pub fn bool seek(self*, i64 index)`](../../lib/std/iter.wky#L976)
- [`@inline pub fn option<u8> peek(self)`](../../lib/std/iter.wky#L983)
- [`@inline pub fn option<u8> peek_prev(self)`](../../lib/std/iter.wky#L986)
- [`@inline pub fn i64 pos(self)`](../../lib/std/iter.wky#L992)
- [`@inline pub fn i64 len(self)`](../../lib/std/iter.wky#L995)
- [`@inline pub fn bool is_empty(self)`](../../lib/std/iter.wky#L998)
- [`@inline pub fn iter_hint size_hint(self)`](../../lib/std/iter.wky#L1001)
- [`@inline pub fn void reset(self*)`](../../lib/std/iter.wky#L1007)
- [`@inline pub fn void to_end(self*)`](../../lib/std/iter.wky#L1010)
- [`@inline pub fn bool advance_by(self*, i64 k)`](../../lib/std/iter.wky#L1013)
- [`@inline pub fn option<u8> nth(self*, i64 k)`](../../lib/std/iter.wky#L1019)
- [`@inline pub fn option<u8> first(self)`](../../lib/std/iter.wky#L1031)
- [`@inline pub fn option<u8> last(self)`](../../lib/std/iter.wky#L1034)
- [`@inline pub fn i64 count(self)`](../../lib/std/iter.wky#L1040)
- [`@inline pub fn bytes_iter skip(self, i64 n) from(self)`](../../lib/std/iter.wky#L1043)
- [`@inline pub fn bytes_iter take(self, i64 n) from(self)`](../../lib/std/iter.wky#L1051)
- [`@inline pub fn rev_iter<bytes_iter> rev(self) from(self)`](../../lib/std/iter.wky#L1059)
- [`@inline pub fn step_iter<bytes_iter> step_by(self, i64 step) from(self)`](../../lib/std/iter.wky#L1062)
- [`@inline pub fn enumerate_iter<bytes_iter> enumerate(self) from(self)`](../../lib/std/iter.wky#L1065)

## `impl chars_iter : bidi_iter`

- [`@inline pub fn option<u32> next(self*)`](../../lib/std/iter.wky#L1123)
- [`@inline pub fn option<u32> prev(self*)`](../../lib/std/iter.wky#L1132)

## `impl chars_iter`

- [`@inline pub fn option<u32> peek(self)`](../../lib/std/iter.wky#L1155)
- [`@inline pub fn option<u32> peek_prev(self)`](../../lib/std/iter.wky#L1162)
- [`@inline pub fn i64 byte_pos(self)`](../../lib/std/iter.wky#L1168)
- [`@inline pub fn i64 byte_len(self)`](../../lib/std/iter.wky#L1171)
- [`@inline pub fn bool is_empty(self)`](../../lib/std/iter.wky#L1174)
- [`@inline pub fn iter_hint size_hint(self)`](../../lib/std/iter.wky#L1177)
- [`@inline pub fn void reset(self*)`](../../lib/std/iter.wky#L1184)
- [`@inline pub fn void to_end(self*)`](../../lib/std/iter.wky#L1187)
- [`pub fn bool advance_by(self*, i64 k)`](../../lib/std/iter.wky#L1190)
- [`pub fn option<u32> nth(self*, i64 k)`](../../lib/std/iter.wky#L1201)
- [`pub fn i64 count(self)`](../../lib/std/iter.wky#L1212)
- [`pub fn option<u32> first(self)`](../../lib/std/iter.wky#L1224)
- [`pub fn option<u32> last(self)`](../../lib/std/iter.wky#L1229)
- [`@inline pub fn rev_bidi_iter<chars_iter> rev(self) from(self)`](../../lib/std/iter.wky#L1234)
- [`@inline pub fn take_iter<chars_iter> take(self, i64 n) from(self)`](../../lib/std/iter.wky#L1237)
- [`@inline pub fn enumerate_iter<chars_iter> enumerate(self) from(self)`](../../lib/std/iter.wky#L1240)

## `impl<I> rev_iter<I> : bidi_iter`

- [`@inline pub fn option<I::item> next(self*)`](../../lib/std/iter.wky#L1254)
- [`@inline pub fn option<I::item> prev(self*)`](../../lib/std/iter.wky#L1257)

## `impl<I> rev_iter<I>`

- [`@inline pub fn bool jump(self*, i64 offset)`](../../lib/std/iter.wky#L1262)
- [`@inline pub fn bool seek(self*, i64 index)`](../../lib/std/iter.wky#L1268)
- [`@inline pub fn option<I::item> at(self, i64 index)`](../../lib/std/iter.wky#L1275)
- [`@inline pub fn option<I::item> peek(self)`](../../lib/std/iter.wky#L1282)
- [`@inline pub fn option<I::item> peek_prev(self)`](../../lib/std/iter.wky#L1285)
- [`@inline pub fn i64 pos(self)`](../../lib/std/iter.wky#L1288)
- [`@inline pub fn i64 len(self)`](../../lib/std/iter.wky#L1291)
- [`@inline pub fn i64 remaining(self)`](../../lib/std/iter.wky#L1294)
- [`@inline pub fn bool is_empty(self)`](../../lib/std/iter.wky#L1297)
- [`@inline pub fn void reset(self*)`](../../lib/std/iter.wky#L1300)
- [`@inline pub fn void to_end(self*)`](../../lib/std/iter.wky#L1303)
- [`@inline pub fn bool advance_by(self*, i64 k)`](../../lib/std/iter.wky#L1306)
- [`@inline pub fn option<I::item> nth(self*, i64 k)`](../../lib/std/iter.wky#L1312)
- [`@inline pub fn i64 count(self)`](../../lib/std/iter.wky#L1320)
- [`@inline pub fn rev_iter<rev_iter<I>> rev(self) from(self)`](../../lib/std/iter.wky#L1323)
- [`@inline pub fn skip_iter<rev_iter<I>> skip(self, i64 n) from(self)`](../../lib/std/iter.wky#L1326)
- [`@inline pub fn take_iter<rev_iter<I>> take(self, i64 n) from(self)`](../../lib/std/iter.wky#L1329)
- [`@inline pub fn step_iter<rev_iter<I>> step_by(self, i64 step) from(self)`](../../lib/std/iter.wky#L1332)
- [`@inline pub fn enumerate_iter<rev_iter<I>> enumerate(self) from(self)`](../../lib/std/iter.wky#L1335)

## `impl<I> rev_bidi_iter<I> : bidi_iter`

- [`@inline pub fn option<I::item> next(self*) from(self)`](../../lib/std/iter.wky#L1355)
- [`@inline pub fn option<I::item> prev(self*) from(self)`](../../lib/std/iter.wky#L1358)

## `impl<I> rev_bidi_iter<I>`

- [`@inline pub fn option<I::item> peek(self) from(self)`](../../lib/std/iter.wky#L1363)
- [`@inline pub fn option<I::item> peek_prev(self) from(self)`](../../lib/std/iter.wky#L1366)
- [`@inline pub fn void reset(self*)`](../../lib/std/iter.wky#L1369)
- [`@inline pub fn void to_end(self*)`](../../lib/std/iter.wky#L1372)

## `impl<I> skip_iter<I> : random_iter`

- [`@inline pub fn option<I::item> next(self*)`](../../lib/std/iter.wky#L1392)
- [`@inline pub fn option<I::item> prev(self*)`](../../lib/std/iter.wky#L1399)
- [`@inline pub fn bool jump(self*, i64 offset)`](../../lib/std/iter.wky#L1406)
- [`@inline pub fn option<I::item> at(self, i64 index)`](../../lib/std/iter.wky#L1415)
- [`@inline pub fn i64 remaining(self)`](../../lib/std/iter.wky#L1421)

## `impl<I> skip_iter<I>`

- [`@inline pub fn bool seek(self*, i64 index)`](../../lib/std/iter.wky#L1426)
- [`@inline pub fn option<I::item> peek(self)`](../../lib/std/iter.wky#L1434)
- [`@inline pub fn option<I::item> peek_prev(self)`](../../lib/std/iter.wky#L1437)
- [`@inline pub fn i64 pos(self)`](../../lib/std/iter.wky#L1443)
- [`@inline pub fn i64 len(self)`](../../lib/std/iter.wky#L1446)
- [`@inline pub fn bool is_empty(self)`](../../lib/std/iter.wky#L1449)
- [`@inline pub fn void reset(self*)`](../../lib/std/iter.wky#L1452)
- [`@inline pub fn void to_end(self*)`](../../lib/std/iter.wky#L1458)
- [`@inline pub fn bool advance_by(self*, i64 k)`](../../lib/std/iter.wky#L1464)
- [`@inline pub fn option<I::item> nth(self*, i64 k)`](../../lib/std/iter.wky#L1470)
- [`@inline pub fn i64 count(self)`](../../lib/std/iter.wky#L1479)
- [`@inline pub fn take_iter<skip_iter<I>> take(self, i64 n) from(self)`](../../lib/std/iter.wky#L1482)
- [`@inline pub fn step_iter<skip_iter<I>> step_by(self, i64 step) from(self)`](../../lib/std/iter.wky#L1485)
- [`@inline pub fn rev_iter<skip_iter<I>> rev(self) from(self)`](../../lib/std/iter.wky#L1488)
- [`@inline pub fn enumerate_iter<skip_iter<I>> enumerate(self) from(self)`](../../lib/std/iter.wky#L1491)

## `impl<I> take_iter<I> : iter`

- [`@inline pub fn option<I::item> next(self*)`](../../lib/std/iter.wky#L1508)

## `impl<I> take_iter<I>`

- [`@inline pub fn option<I::item> prev(self*)`](../../lib/std/iter.wky#L1522)
- [`@inline pub fn bool jump(self*, i64 offset)`](../../lib/std/iter.wky#L1534)
- [`@inline pub fn bool seek(self*, i64 index)`](../../lib/std/iter.wky#L1543)
- [`@inline pub fn option<I::item> at(self, i64 index)`](../../lib/std/iter.wky#L1551)
- [`@inline pub fn option<I::item> peek(self)`](../../lib/std/iter.wky#L1557)
- [`@inline pub fn option<I::item> peek_prev(self)`](../../lib/std/iter.wky#L1563)
- [`@inline pub fn i64 pos(self)`](../../lib/std/iter.wky#L1569)
- [`@inline pub fn i64 len(self)`](../../lib/std/iter.wky#L1572)
- [`@inline pub fn i64 remaining(self)`](../../lib/std/iter.wky#L1575)
- [`@inline pub fn bool is_empty(self)`](../../lib/std/iter.wky#L1578)
- [`@inline pub fn void reset(self*)`](../../lib/std/iter.wky#L1581)
- [`@inline pub fn void to_end(self*)`](../../lib/std/iter.wky#L1587)
- [`@inline pub fn i64 count(self)`](../../lib/std/iter.wky#L1595)
- [`@inline pub fn rev_iter<take_iter<I>> rev(self) from(self)`](../../lib/std/iter.wky#L1598)
- [`@inline pub fn step_iter<take_iter<I>> step_by(self, i64 step) from(self)`](../../lib/std/iter.wky#L1601)
- [`@inline pub fn enumerate_iter<take_iter<I>> enumerate(self) from(self)`](../../lib/std/iter.wky#L1604)

## `impl<I> step_iter<I> : random_iter`

- [`@inline pub fn option<I::item> next(self*)`](../../lib/std/iter.wky#L1617)
- [`@inline pub fn option<I::item> prev(self*)`](../../lib/std/iter.wky#L1625)
- [`@inline pub fn bool jump(self*, i64 offset)`](../../lib/std/iter.wky#L1633)
- [`@inline pub fn option<I::item> at(self, i64 index)`](../../lib/std/iter.wky#L1641)
- [`@inline pub fn i64 remaining(self)`](../../lib/std/iter.wky#L1647)

## `impl<I> step_iter<I>`

- [`@inline pub fn bool seek(self*, i64 index)`](../../lib/std/iter.wky#L1652)
- [`@inline pub fn option<I::item> peek(self)`](../../lib/std/iter.wky#L1659)
- [`@inline pub fn option<I::item> peek_prev(self)`](../../lib/std/iter.wky#L1662)
- [`@inline pub fn i64 pos(self)`](../../lib/std/iter.wky#L1668)
- [`@inline pub fn i64 len(self)`](../../lib/std/iter.wky#L1671)
- [`@inline pub fn bool is_empty(self)`](../../lib/std/iter.wky#L1674)
- [`@inline pub fn void reset(self*)`](../../lib/std/iter.wky#L1677)
- [`@inline pub fn void to_end(self*)`](../../lib/std/iter.wky#L1680)
- [`@inline pub fn bool advance_by(self*, i64 k)`](../../lib/std/iter.wky#L1683)
- [`@inline pub fn option<I::item> nth(self*, i64 k)`](../../lib/std/iter.wky#L1689)
- [`@inline pub fn i64 count(self)`](../../lib/std/iter.wky#L1698)
- [`@inline pub fn rev_iter<step_iter<I>> rev(self) from(self)`](../../lib/std/iter.wky#L1701)
- [`@inline pub fn skip_iter<step_iter<I>> skip(self, i64 n) from(self)`](../../lib/std/iter.wky#L1704)
- [`@inline pub fn take_iter<step_iter<I>> take(self, i64 n) from(self)`](../../lib/std/iter.wky#L1707)
- [`@inline pub fn enumerate_iter<step_iter<I>> enumerate(self) from(self)`](../../lib/std/iter.wky#L1710)

## `impl<I> step_fwd_iter<I> : iter`

- [`@inline pub fn option<I::item> next(self*)`](../../lib/std/iter.wky#L1731)

## `impl<I> enumerate_iter<I> : iter`

- [`@inline pub fn option<(i64, I::item)> next(self*)`](../../lib/std/iter.wky#L1756)

## `impl<I> enumerate_iter<I>`

- [`@inline pub fn option<(i64, I::item)> prev(self*)`](../../lib/std/iter.wky#L1770)
- [`@inline pub fn bool jump(self*, i64 offset)`](../../lib/std/iter.wky#L1782)
- [`@inline pub fn bool seek(self*, i64 index)`](../../lib/std/iter.wky#L1789)
- [`@inline pub fn i64 pos(self)`](../../lib/std/iter.wky#L1796)
- [`@inline pub fn i64 len(self)`](../../lib/std/iter.wky#L1799)
- [`@inline pub fn i64 remaining(self)`](../../lib/std/iter.wky#L1802)
- [`@inline pub fn bool is_empty(self)`](../../lib/std/iter.wky#L1805)
- [`@inline pub fn void reset(self*)`](../../lib/std/iter.wky#L1808)
- [`@inline pub fn void to_end(self*)`](../../lib/std/iter.wky#L1814)
- [`@inline pub fn i64 count(self)`](../../lib/std/iter.wky#L1820)

## `impl<A, B> zip_iter<A, B> : iter`

- [`@inline pub fn option<(A::item, B::item)> next(self*)`](../../lib/std/iter.wky#L1832)

## `impl<A, B> zip_iter<A, B>`

- [`@inline pub fn option<(A::item, B::item)> prev(self*)`](../../lib/std/iter.wky#L1851)
- [`@inline pub fn bool jump(self*, i64 offset)`](../../lib/std/iter.wky#L1868)
- [`@inline pub fn bool seek(self*, i64 index)`](../../lib/std/iter.wky#L1881)
- [`@inline pub fn i64 pos(self)`](../../lib/std/iter.wky#L1887)
- [`@inline pub fn i64 len(self)`](../../lib/std/iter.wky#L1890)
- [`@inline pub fn i64 remaining(self)`](../../lib/std/iter.wky#L1893)
- [`@inline pub fn bool is_empty(self)`](../../lib/std/iter.wky#L1896)
- [`@inline pub fn void reset(self*)`](../../lib/std/iter.wky#L1899)
- [`@inline pub fn void to_end(self*)`](../../lib/std/iter.wky#L1906)
- [`@inline pub fn i64 count(self)`](../../lib/std/iter.wky#L1911)
- [`@inline pub fn rev_iter<zip_iter<A, B>> rev(self) from(self)`](../../lib/std/iter.wky#L1914)
- [`@inline pub fn skip_iter<zip_iter<A, B>> skip(self, i64 n) from(self)`](../../lib/std/iter.wky#L1917)
- [`@inline pub fn take_iter<zip_iter<A, B>> take(self, i64 n) from(self)`](../../lib/std/iter.wky#L1920)
- [`@inline pub fn step_iter<zip_iter<A, B>> step_by(self, i64 step) from(self)`](../../lib/std/iter.wky#L1923)
- [`@inline pub fn enumerate_iter<zip_iter<A, B>> enumerate(self) from(self)`](../../lib/std/iter.wky#L1926)

## `impl<A, B> chain_iter<A, B> : random_iter`

- [`@inline pub fn option<A::item> next(self*)`](../../lib/std/iter.wky#L1949)
- [`@inline pub fn option<A::item> prev(self*)`](../../lib/std/iter.wky#L1960)
- [`@inline pub fn bool jump(self*, i64 offset)`](../../lib/std/iter.wky#L1970)
- [`@inline pub fn option<A::item> at(self, i64 index)`](../../lib/std/iter.wky#L1985)
- [`@inline pub fn i64 remaining(self)`](../../lib/std/iter.wky#L1992)

## `impl<A, B> chain_iter<A, B>`

- [`@inline pub fn bool seek(self*, i64 index)`](../../lib/std/iter.wky#L1997)
- [`@inline pub fn option<A::item> peek(self)`](../../lib/std/iter.wky#L2003)
- [`@inline pub fn option<A::item> peek_prev(self)`](../../lib/std/iter.wky#L2006)
- [`@inline pub fn i64 pos(self)`](../../lib/std/iter.wky#L2012)
- [`@inline pub fn i64 len(self)`](../../lib/std/iter.wky#L2015)
- [`@inline pub fn bool is_empty(self)`](../../lib/std/iter.wky#L2018)
- [`@inline pub fn void reset(self*)`](../../lib/std/iter.wky#L2021)
- [`@inline pub fn void to_end(self*)`](../../lib/std/iter.wky#L2028)
- [`@inline pub fn i64 count(self)`](../../lib/std/iter.wky#L2035)
- [`@inline pub fn rev_iter<chain_iter<A, B>> rev(self) from(self)`](../../lib/std/iter.wky#L2038)
- [`@inline pub fn skip_iter<chain_iter<A, B>> skip(self, i64 n) from(self)`](../../lib/std/iter.wky#L2041)
- [`@inline pub fn take_iter<chain_iter<A, B>> take(self, i64 n) from(self)`](../../lib/std/iter.wky#L2044)
- [`@inline pub fn step_iter<chain_iter<A, B>> step_by(self, i64 step) from(self)`](../../lib/std/iter.wky#L2047)
- [`@inline pub fn enumerate_iter<chain_iter<A, B>> enumerate(self) from(self)`](../../lib/std/iter.wky#L2050)

## `impl<T> chunks_iter<T> : random_iter`

- [`@inline pub fn option<[]T> at(self, i64 index) from(self)`](../../lib/std/iter.wky#L2077)
- [`@inline pub fn option<[]T> next(self*) from(self)`](../../lib/std/iter.wky#L2086)
- [`@inline pub fn option<[]T> prev(self*) from(self)`](../../lib/std/iter.wky#L2097)
- [`@inline pub fn bool jump(self*, i64 offset)`](../../lib/std/iter.wky#L2109)
- [`@inline pub fn i64 remaining(self)`](../../lib/std/iter.wky#L2117)

## `impl<T> chunks_iter<T>`

- [`@inline pub fn bool seek(self*, i64 index)`](../../lib/std/iter.wky#L2122)
- [`@inline pub fn i64 pos(self)`](../../lib/std/iter.wky#L2129)
- [`@inline pub fn i64 len(self)`](../../lib/std/iter.wky#L2132)
- [`@inline pub fn bool is_empty(self)`](../../lib/std/iter.wky#L2135)
- [`@inline pub fn void reset(self*)`](../../lib/std/iter.wky#L2138)
- [`@inline pub fn void to_end(self*)`](../../lib/std/iter.wky#L2141)
- [`@inline pub fn i64 count(self)`](../../lib/std/iter.wky#L2144)
- [`@inline pub fn option<[]T> peek(self) from(self)`](../../lib/std/iter.wky#L2147)
- [`@inline pub fn option<[]T> peek_prev(self) from(self)`](../../lib/std/iter.wky#L2150)
- [`@inline pub fn rev_iter<chunks_iter<T>> rev(self) from(self)`](../../lib/std/iter.wky#L2153)
- [`@inline pub fn skip_iter<chunks_iter<T>> skip(self, i64 n) from(self)`](../../lib/std/iter.wky#L2156)
- [`@inline pub fn take_iter<chunks_iter<T>> take(self, i64 n) from(self)`](../../lib/std/iter.wky#L2159)
- [`@inline pub fn step_iter<chunks_iter<T>> step_by(self, i64 step) from(self)`](../../lib/std/iter.wky#L2162)
- [`@inline pub fn enumerate_iter<chunks_iter<T>> enumerate(self) from(self)`](../../lib/std/iter.wky#L2165)

## `impl<T> windows_iter<T> : random_iter`

- [`@inline pub fn option<[]T> at(self, i64 index) from(self)`](../../lib/std/iter.wky#L2183)
- [`@inline pub fn option<[]T> next(self*) from(self)`](../../lib/std/iter.wky#L2189)
- [`@inline pub fn option<[]T> prev(self*) from(self)`](../../lib/std/iter.wky#L2197)
- [`@inline pub fn bool jump(self*, i64 offset)`](../../lib/std/iter.wky#L2206)
- [`@inline pub fn i64 remaining(self)`](../../lib/std/iter.wky#L2214)

## `impl<T> windows_iter<T>`

- [`@inline pub fn bool seek(self*, i64 index)`](../../lib/std/iter.wky#L2219)
- [`@inline pub fn i64 pos(self)`](../../lib/std/iter.wky#L2226)
- [`@inline pub fn i64 len(self)`](../../lib/std/iter.wky#L2229)
- [`@inline pub fn bool is_empty(self)`](../../lib/std/iter.wky#L2232)
- [`@inline pub fn void reset(self*)`](../../lib/std/iter.wky#L2235)
- [`@inline pub fn void to_end(self*)`](../../lib/std/iter.wky#L2238)
- [`@inline pub fn i64 count(self)`](../../lib/std/iter.wky#L2241)
- [`@inline pub fn option<[]T> peek(self) from(self)`](../../lib/std/iter.wky#L2244)
- [`@inline pub fn option<[]T> peek_prev(self) from(self)`](../../lib/std/iter.wky#L2247)
- [`@inline pub fn rev_iter<windows_iter<T>> rev(self) from(self)`](../../lib/std/iter.wky#L2250)
- [`@inline pub fn skip_iter<windows_iter<T>> skip(self, i64 n) from(self)`](../../lib/std/iter.wky#L2253)
- [`@inline pub fn take_iter<windows_iter<T>> take(self, i64 n) from(self)`](../../lib/std/iter.wky#L2256)
- [`@inline pub fn step_iter<windows_iter<T>> step_by(self, i64 step) from(self)`](../../lib/std/iter.wky#L2259)
- [`@inline pub fn enumerate_iter<windows_iter<T>> enumerate(self) from(self)`](../../lib/std/iter.wky#L2262)
