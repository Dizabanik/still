# `std.time`

[Library index](README.md) · [Guide](../library/services.md) · [Source](../../lib/std/time.wky)

`import std.time;`

## Types

- [`pub enum time_err { overflow, underflow, invalid_date, invalid_time, clock_error }`](../../lib/std/time.wky#L8)
- [`pub struct duration { pub u64 ns; }`](../../lib/std/time.wky#L16)
- [`pub struct instant { pub u64 ns; }`](../../lib/std/time.wky#L20)
- [`pub struct timestamp { pub i64 unix_ns; }`](../../lib/std/time.wky#L24)
- [`pub struct date { pub i32 year; pub u8 month; pub u8 day; }`](../../lib/std/time.wky#L28)
- [`pub struct time { pub u8 hour; pub u8 minute; pub u8 second; pub u32 nanos; }`](../../lib/std/time.wky#L34)
- [`pub struct date_time { pub date date; pub time time; }`](../../lib/std/time.wky#L41)
- [`pub struct mock_clock { pub u64 mono_ns; pub i64 wall_ns; }`](../../lib/std/time.wky#L46)

## Constants

- [`pub const u64 NS_PER_US = 1000;`](../../lib/std/time.wky#L51)
- [`pub const u64 NS_PER_MS = 1000000;`](../../lib/std/time.wky#L52)
- [`pub const u64 NS_PER_SEC = 1000000000;`](../../lib/std/time.wky#L53)
- [`pub const u64 NS_PER_MIN = 60000000000;`](../../lib/std/time.wky#L54)
- [`pub const u64 NS_PER_HOUR = 3600000000000;`](../../lib/std/time.wky#L55)

## Functions

- [`@noalloc pub fn duration duration_from_ns(u64 ns)`](../../lib/std/time.wky#L57)
- [`@noalloc pub fn result<duration, time_err> duration_from_us(u64 us)`](../../lib/std/time.wky#L62)
- [`@noalloc pub fn result<duration, time_err> duration_from_ms(u64 ms)`](../../lib/std/time.wky#L68)
- [`@noalloc pub fn result<duration, time_err> duration_from_secs(u64 secs)`](../../lib/std/time.wky#L74)
- [`@noalloc pub fn result<duration, time_err> duration_from_mins(u64 mins)`](../../lib/std/time.wky#L80)
- [`@noalloc pub fn result<duration, time_err> duration_from_hours(u64 hours)`](../../lib/std/time.wky#L86)
- [`@noalloc pub fn result<duration, time_err> duration_add(duration a, duration b)`](../../lib/std/time.wky#L92)
- [`@noalloc pub fn result<duration, time_err> duration_sub(duration a, duration b)`](../../lib/std/time.wky#L98)
- [`@noalloc pub fn result<instant, time_err> instant_add(instant t, duration d)`](../../lib/std/time.wky#L104)
- [`@noalloc pub fn result<duration, time_err> instant_elapsed(instant start, instant now)`](../../lib/std/time.wky#L110)
- [`@noalloc pub fn bool instant_deadline_reached(instant deadline, instant now)`](../../lib/std/time.wky#L116)
- [`pub fn result<instant, time_err> instant_now()`](../../lib/std/time.wky#L121)
- [`pub fn result<timestamp, time_err> timestamp_now()`](../../lib/std/time.wky#L129)
- [`@noalloc pub fn mock_clock mock_clock_new(u64 start_mono_ns, i64 start_wall_ns)`](../../lib/std/time.wky#L137)
- [`@noalloc pub fn instant mock_clock_instant(mock_clock c)`](../../lib/std/time.wky#L142)
- [`@noalloc pub fn timestamp mock_clock_timestamp(mock_clock c)`](../../lib/std/time.wky#L147)
- [`@noalloc pub fn result<i32, time_err> mock_clock_advance(mut mock_clock c, duration d)`](../../lib/std/time.wky#L152)
- [`@noalloc pub fn bool is_leap_year(i32 y)`](../../lib/std/time.wky#L163)
- [`@noalloc pub fn u8 days_in_month(i32 y, u8 m)`](../../lib/std/time.wky#L168)
- [`@noalloc pub fn bool date_is_valid(date d)`](../../lib/std/time.wky#L176)
- [`@noalloc pub fn bool time_is_valid(time t)`](../../lib/std/time.wky#L183)
- [`@noalloc pub fn result<i64, time_err> date_to_unix_days(date d)`](../../lib/std/time.wky#L189)
- [`@noalloc pub fn date unix_days_to_date(i64 z_in)`](../../lib/std/time.wky#L205)
- [`@noalloc pub fn result<timestamp, time_err> datetime_to_timestamp(date_time dt)`](../../lib/std/time.wky#L220)
- [`@noalloc pub fn date_time timestamp_to_datetime(timestamp ts)`](../../lib/std/time.wky#L236)
