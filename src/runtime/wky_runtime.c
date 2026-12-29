#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

#include <errno.h>
#include <locale.h>
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <unistd.h>

static uint64_t slice_word(const unsigned char *data, unsigned width) {
    switch (width) {
        case 1: return *data;
        case 2: { uint16_t x; memcpy(&x, data, sizeof(x)); return x; }
        case 4: { uint32_t x; memcpy(&x, data, sizeof(x)); return x; }
        default: { uint64_t x; memcpy(&x, data, sizeof(x)); return x; }
    }
}

/* Numeric category is unsigned, signed, floating point, or bool. */
static int32_t slice_scalar_order(const unsigned char *a, const unsigned char *b,
                                   unsigned width, unsigned category) {
    if (category == 2) {
        double x, y;
        if (width == 4) {
            float left, right;
            memcpy(&left, a, sizeof(left));
            memcpy(&right, b, sizeof(right));
            x = left;
            y = right;
        } else {
            memcpy(&x, a, sizeof(x));
            memcpy(&y, b, sizeof(y));
        }
        if (isnan(x) || isnan(y)) return 2;
        return (x > y) - (x < y);
    }
    if (width == 16) {
        unsigned __int128 x, y;
        memcpy(&x, a, sizeof(x));
        memcpy(&y, b, sizeof(y));
        if (category == 1) {
            unsigned __int128 sign = ((unsigned __int128)1) << 127;
            x ^= sign;
            y ^= sign;
        }
        return (x > y) - (x < y);
    }
    uint64_t x = slice_word(a, width), y = slice_word(b, width);
    if (category == 1) {
        uint64_t sign = UINT64_C(1) << (width * 8 - 1);
        x ^= sign;
        y ^= sign;
    } else if (category == 3) {
        x &= 1;
        y &= 1;
    }
    return (x > y) - (x < y);
}

int32_t __wky_slice_compare(const unsigned char *a, uint64_t a_len, const unsigned char *b,
                           uint64_t b_len, uint32_t width, uint32_t category) {
    uint64_t count = a_len < b_len ? a_len : b_len;
    for (uint64_t i = 0; i < count; ++i) {
        int32_t order = slice_scalar_order(a + i * width, b + i * width, width, category);
        if (order) return order;
    }
    return (a_len > b_len) - (a_len < b_len);
}

int32_t __wky_slice_ct_eq(const volatile unsigned char *a, uint64_t a_len,
                         const volatile unsigned char *b, uint64_t b_len, uint32_t width, uint32_t category) {
    if (a_len != b_len) return 0;
    unsigned difference = 0;
    unsigned mask = category == 3 ? 1u : 255u;
    for (uint64_t i = 0; i < a_len * width; ++i)
        difference |= (a[i] ^ b[i]) & mask;
    return difference == 0;
}

uint64_t __wky_slice_search(const unsigned char *data, uint64_t len, const unsigned char *needle,
                           uint64_t needle_len, uint32_t width, uint32_t category, uint32_t count) {
    if (!needle_len) return count ? len + 1 : 0;
    if (needle_len > len) return count ? 0 : UINT64_MAX;
    uint64_t matches = 0;
    for (uint64_t i = 0; i <= len - needle_len; ++i) {
        int match = needle_len > 1
            ? !memcmp(data + i * width, needle, needle_len)
            : slice_scalar_order(data + i * width, needle, width, category) == 0;
        if (!match) continue;
        if (!count) return i;
        ++matches;
        i += needle_len - 1;
    }
    return count ? matches : UINT64_MAX;
}

static int slice_is_nan(const unsigned char *data, unsigned width) {
    if (width == 4) {
        float value;
        memcpy(&value, data, sizeof(value));
        return isnan(value);
    }
    double value;
    memcpy(&value, data, sizeof(value));
    return isnan(value);
}

static int slice_sort_less(const unsigned char *a, const unsigned char *b, unsigned width, unsigned category) {
    int32_t result = slice_scalar_order(a, b, width, category);
    return result == 2 ? !slice_is_nan(a, width) && slice_is_nan(b, width) : result < 0;
}

static void slice_swap(unsigned char *a, unsigned char *b, unsigned width) {
    unsigned char temp[16];
    memcpy(temp, a, width);
    memcpy(a, b, width);
    memcpy(b, temp, width);
}

static void slice_sift(unsigned char *data, uint64_t root, uint64_t len, unsigned width, unsigned category) {
    while (root < len / 2) {
        uint64_t child = 2 * root + 1;
        if (child + 1 < len && slice_sort_less(data + child * width, data + (child + 1) * width, width, category))
            ++child;
        if (!slice_sort_less(data + root * width, data + child * width, width, category)) return;
        slice_swap(data + root * width, data + child * width, width);
        root = child;
    }
}

void __wky_slice_sort(unsigned char *data, uint64_t len, uint32_t width, uint32_t category) {
    for (uint64_t root = len / 2; root; --root)
        slice_sift(data, root - 1, len, width, category);
    while (len > 1) {
        --len;
        slice_swap(data, data + len * width, width);
        slice_sift(data, 0, len, width, category);
    }
}

int32_t __wky_vec_replace(void *slot, uint64_t lo, uint64_t hi, const unsigned char *source,
                           uint64_t count, uint64_t width) {
    void *data;
    uint64_t len, cap;
    /* The vec descriptor uses the native pointer followed by two u64s. */
    unsigned char *state = slot;
    memcpy(&data, state, sizeof(data));
    memcpy(&len, state + sizeof(data), sizeof(len));
    memcpy(&cap, state + sizeof(data) + sizeof(len), sizeof(cap));
    if (lo > hi || hi > len || !width) return 1;
    uint64_t remaining = len - (hi - lo);
    uint64_t maximum = INT64_MAX / width;
    if (remaining > maximum || count > maximum - remaining) return 1;
    uint64_t next_len = remaining + count;
    unsigned char *scratch = NULL;
    const unsigned char *copy_src = source;
    if (count && source && data) {
        uintptr_t src_addr = (uintptr_t)source;
        uintptr_t data_addr = (uintptr_t)data;
        size_t old_bytes = (size_t)(len * width);
        if (src_addr >= data_addr && src_addr - data_addr < old_bytes) {
            size_t copy_bytes = (size_t)(count * width);
            scratch = malloc(copy_bytes);
            if (!scratch) return 2;
            memcpy(scratch, source, copy_bytes);
            copy_src = scratch;
        }
    }
    if (next_len > cap) {
        uint64_t next_cap = cap > maximum / 2 ? maximum : cap * 2;
        if (next_cap < next_len) next_cap = next_len;
        void *larger = realloc(data, next_cap * width);
        if (!larger) { free(scratch); return 2; }
        data = larger;
        cap = next_cap;
    }
    unsigned char *bytes = data;
    if (len != hi)
        memmove(bytes + (lo + count) * width, bytes + hi * width, (len - hi) * width);
    if (count) memcpy(bytes + lo * width, copy_src, count * width);
    free(scratch);
    memcpy(state, &data, sizeof(data));
    memcpy(state + sizeof(data), &next_len, sizeof(next_len));
    memcpy(state + sizeof(data) + sizeof(len), &cap, sizeof(cap));
    return 0;
}

/* Locale-independent primitives for the Whisky string library. */
int32_t wky_text_parse_f64(const char *text, uint64_t len, double *out) {
    char small[128];
    if (len >= SIZE_MAX) return 2;
    char *buf = len < sizeof(small) ? small : malloc((size_t)len + 1);
    if (!buf) return 2;
    locale_t locale = newlocale(LC_NUMERIC_MASK, "C", (locale_t)0);
    if (!locale) {
        if (buf != small) free(buf);
        return 2;
    }
    locale_t previous = uselocale(locale);
    if (!previous) {
        freelocale(locale);
        if (buf != small) free(buf);
        return 2;
    }
    memcpy(buf, text, (size_t)len);
    buf[len] = '\0';
    char *end = NULL;
    errno = 0;
    double value = strtod(buf, &end);
    int32_t status = (end == buf || end != buf + len) ? 1 :
        (!isfinite(value) || (errno == ERANGE && value == 0.0)) ? 3 : 0;
    uselocale(previous);
    freelocale(locale);
    if (buf != small) free(buf);
    if (!status) *out = value;
    return status;
}

int32_t wky_text_format_f64(char *buffer, uint64_t capacity, double value) {
    locale_t locale = newlocale(LC_NUMERIC_MASK, "C", (locale_t)0);
    if (!locale) return -1;
    locale_t previous = uselocale(locale);
    if (!previous) {
        freelocale(locale);
        return -1;
    }
    int written = snprintf(buffer, capacity, "%.17g", value);
    uselocale(previous);
    freelocale(locale);
    return written;
}

#define WKY_IO_BUF_SIZE 65536

static char __wky_io_buf[WKY_IO_BUF_SIZE];
static size_t __wky_io_pos = 0;
static int __wky_io_inited = 0;
static int __wky_io_line_buffered = 0;

static const char __wky_digits_2[201] =
    "00010203040506070809"
    "10111213141516171819"
    "20212223242526272829"
    "30313233343536373839"
    "40414243444546474849"
    "50515253545556575859"
    "60616263646566676869"
    "70717273747576777879"
    "80818283848586878889"
    "90919293949596979899";

void __wky_flush(void) {
    if (__wky_io_pos > 0) {
        fwrite(__wky_io_buf, 1, __wky_io_pos, stdout);
        __wky_io_pos = 0;
    }
}

void __wky_io_init(void) {
    if (__wky_io_inited) return;
    __wky_io_inited = 1;
    __wky_io_line_buffered = isatty(1) ? 1 : 0;
    atexit(__wky_flush);
}

static inline void __wky_ensure_cap(size_t need) {
    if (__wky_io_pos + need > WKY_IO_BUF_SIZE) {
        __wky_flush();
    }
}

void __wky_print_str(const char *s, int64_t len) {
    if (!__wky_io_inited) __wky_io_init();
    if (len <= 0 || !s) return;
    if ((size_t)len > WKY_IO_BUF_SIZE) {
        __wky_flush();
        fwrite(s, 1, (size_t)len, stdout);
        return;
    }
    __wky_ensure_cap((size_t)len);
    memcpy(__wky_io_buf + __wky_io_pos, s, (size_t)len);
    __wky_io_pos += (size_t)len;
}

void __wky_print_cstr(const char *s) {
    if (!s) return;
    const char *p = s;
    while (*p) p++;
    __wky_print_str(s, (int64_t)(p - s));
}

void __wky_print_char(char c) {
    if (!__wky_io_inited) __wky_io_init();
    __wky_ensure_cap(1);
    __wky_io_buf[__wky_io_pos++] = c;
    if (c == '\n' && __wky_io_line_buffered) {
        __wky_flush();
    }
}

void __wky_print_nl(void) {
    __wky_print_char('\n');
}

void __wky_print_bool(int b) {
    if (b) {
        __wky_print_str("true", 4);
    } else {
        __wky_print_str("false", 5);
    }
}

void __wky_print_u64(uint64_t u) {
    if (!__wky_io_inited) __wky_io_init();
    __wky_ensure_cap(24);
    char tmp[24];
    char *p = tmp + sizeof(tmp);
    while (u >= 100) {
        uint64_t q = u / 100;
        uint32_t r = (uint32_t)(u - q * 100);
        u = q;
        p -= 2;
        memcpy(p, &__wky_digits_2[r * 2], 2);
    }
    if (u < 10) {
        *--p = '0' + (char)u;
    } else {
        p -= 2;
        memcpy(p, &__wky_digits_2[u * 2], 2);
    }
    size_t n = (size_t)((tmp + sizeof(tmp)) - p);
    memcpy(__wky_io_buf + __wky_io_pos, p, n);
    __wky_io_pos += n;
}

void __wky_print_i64(int64_t v) {
    if (v < 0) {
        __wky_print_char('-');
        __wky_print_u64(0 - (uint64_t)v);
    } else {
        __wky_print_u64((uint64_t)v);
    }
}

void __wky_print_hex(uint64_t u, int uppercase) {
    if (!__wky_io_inited) __wky_io_init();
    __wky_ensure_cap(20);
    static const char hex_lower[] = "0123456789abcdef";
    static const char hex_upper[] = "0123456789ABCDEF";
    const char *hex_digits = uppercase ? hex_upper : hex_lower;
    char tmp[20];
    char *p = tmp + sizeof(tmp);
    if (u == 0) {
        *--p = '0';
    } else {
        while (u > 0) {
            *--p = hex_digits[u & 0xf];
            u >>= 4;
        }
    }
    size_t n = (size_t)((tmp + sizeof(tmp)) - p);
    memcpy(__wky_io_buf + __wky_io_pos, p, n);
    __wky_io_pos += n;
}

void __wky_print_pad_i64(int64_t v, int width, char pad_char) {
    if (!__wky_io_inited) __wky_io_init();
    char tmp[32];
    int neg = 0;
    uint64_t u;
    if (v < 0) {
        neg = 1;
        u = 0 - (uint64_t)v;
    } else {
        u = (uint64_t)v;
    }
    char *p = tmp + sizeof(tmp);
    while (u >= 100) {
        uint64_t q = u / 100;
        uint32_t r = (uint32_t)(u - q * 100);
        u = q;
        p -= 2;
        memcpy(p, &__wky_digits_2[r * 2], 2);
    }
    if (u < 10) {
        *--p = '0' + (char)u;
    } else {
        p -= 2;
        memcpy(p, &__wky_digits_2[u * 2], 2);
    }
    int num_len = (int)((tmp + sizeof(tmp)) - p);
    int total_len = num_len + neg;
    int pad_len = width > total_len ? width - total_len : 0;
    if ((size_t)total_len + (size_t)pad_len > WKY_IO_BUF_SIZE) {
        if (neg && pad_char == '0') {
            __wky_print_char('-');
            neg = 0;
        }
        while (pad_len > 0) {
            size_t chunk = (size_t)pad_len > WKY_IO_BUF_SIZE ? WKY_IO_BUF_SIZE : (size_t)pad_len;
            __wky_ensure_cap(chunk);
            memset(__wky_io_buf + __wky_io_pos, pad_char, chunk);
            __wky_io_pos += chunk;
            pad_len -= (int)chunk;
        }
        if (neg) __wky_print_char('-');
        __wky_print_str(p, num_len);
        return;
    }
    __wky_ensure_cap((size_t)(total_len + pad_len));
    if (neg && pad_char == '0') {
        __wky_io_buf[__wky_io_pos++] = '-';
        neg = 0;
    }
    memset(__wky_io_buf + __wky_io_pos, pad_char, (size_t)pad_len);
    __wky_io_pos += (size_t)pad_len;
    if (neg) {
        __wky_io_buf[__wky_io_pos++] = '-';
    }
    memcpy(__wky_io_buf + __wky_io_pos, p, (size_t)num_len);
    __wky_io_pos += (size_t)num_len;
}

static uint64_t __wky_udiv128by64_norm(uint64_t un32, uint64_t un10, uint64_t vn) {
    /* Requires un32 < vn and (vn >> 63) == 1. */
    static const uint64_t B = UINT64_C(1) << 32;
    uint64_t vn1 = vn >> 32;
    uint64_t vn0 = vn & 0xFFFFFFFFULL;
    uint64_t un1 = un10 >> 32;
    uint64_t un0 = un10 & 0xFFFFFFFFULL;
    uint64_t q1 = un32 / vn1;
    uint64_t rhat = un32 - q1 * vn1;
    while (q1 >= B || q1 * vn0 > ((rhat << 32) | un1)) {
        q1--;
        rhat += vn1;
        if (rhat >= B) break;
    }
    uint64_t un21 = (un32 << 32) + un1 - q1 * vn;
    uint64_t q0 = un21 / vn1;
    rhat = un21 - q0 * vn1;
    while (q0 >= B || q0 * vn0 > ((rhat << 32) | un0)) {
        q0--;
        rhat += vn1;
        if (rhat >= B) break;
    }
    return (q1 << 32) | q0;
}

/* Fast exact 128-bit unsigned division using normalized 2x64 Knuth division.
 * Caller guarantees d != 0. */
unsigned __int128 __wky_udiv128(unsigned __int128 n, unsigned __int128 d) {
    uint64_t nh = (uint64_t)(n >> 64), nl = (uint64_t)n;
    uint64_t dh = (uint64_t)(d >> 64), dl = (uint64_t)d;
    if (dh == 0) {
        if (nh == 0) return (unsigned __int128)(nl / dl);
        int s = __builtin_clzll(dl);
        uint64_t vn = dl << s;
        if (nh < dl) {
            uint64_t un32 = (s == 0) ? nh : ((nh << s) | (nl >> (64 - s)));
            return (unsigned __int128)__wky_udiv128by64_norm(un32, nl << s, vn);
        }
        uint64_t qh = nh / dl;
        uint64_t rh = nh - qh * dl;
        uint64_t un32 = (s == 0) ? rh : ((rh << s) | (nl >> (64 - s)));
        uint64_t ql = __wky_udiv128by64_norm(un32, nl << s, vn);
        return (((unsigned __int128)qh) << 64) | (unsigned __int128)ql;
    }
    if (dh > nh || d > n) return 0;
    if (dh >= (UINT64_C(1) << 63)) return 1;
    int s = __builtin_clzll(dh);
    unsigned __int128 ds = d << s;
    unsigned __int128 nhs = n >> (64 - s);
    uint64_t q = __wky_udiv128by64_norm((uint64_t)(nhs >> 64), (uint64_t)nhs, (uint64_t)(ds >> 64));
    unsigned __int128 prod;
    if (q != 0 && (__builtin_mul_overflow((unsigned __int128)q, d, &prod) || prod > n)) {
        q--;
        if (q != 0 && (__builtin_mul_overflow((unsigned __int128)q, d, &prod) || prod > n))
            q--;
    }
    return (unsigned __int128)q;
}

static size_t __wky_fmt_u128(unsigned __int128 u, char tmp[48]) {
    static const uint64_t P19 = UINT64_C(10000000000000000000);
    char *p = tmp + 48;
    if (u == 0) {
        *--p = '0';
        return 1;
    }
    while (u >= P19) {
        unsigned __int128 q = u / P19;
        uint64_t chunk = (uint64_t)(u - q * P19);
        u = q;
        for (int i = 0; i < 9; ++i) {
            uint64_t cq = chunk / 100;
            uint32_t cr = (uint32_t)(chunk - cq * 100);
            chunk = cq;
            p -= 2;
            memcpy(p, &__wky_digits_2[cr * 2], 2);
        }
        *--p = '0' + (char)chunk;
    }
    uint64_t rem = (uint64_t)u;
    while (rem >= 100) {
        uint64_t rq = rem / 100;
        uint32_t rr = (uint32_t)(rem - rq * 100);
        rem = rq;
        p -= 2;
        memcpy(p, &__wky_digits_2[rr * 2], 2);
    }
    if (rem < 10) {
        *--p = '0' + (char)rem;
    } else {
        p -= 2;
        memcpy(p, &__wky_digits_2[rem * 2], 2);
    }
    return (size_t)((tmp + 48) - p);
}

void __wky_print_u128(unsigned __int128 u) {
    if (!__wky_io_inited) __wky_io_init();
    char tmp[48];
    size_t n = __wky_fmt_u128(u, tmp);
    __wky_ensure_cap(n);
    memcpy(__wky_io_buf + __wky_io_pos, tmp + 48 - n, n);
    __wky_io_pos += n;
}

void __wky_print_i128(__int128 v) {
    if (v < 0) {
        __wky_print_char('-');
        __wky_print_u128(((unsigned __int128)0) - (unsigned __int128)v);
    } else {
        __wky_print_u128((unsigned __int128)v);
    }
}

void __wky_print_hex128(unsigned __int128 u, int uppercase) {
    if (!__wky_io_inited) __wky_io_init();
    __wky_ensure_cap(36);
    static const char hex_lower[] = "0123456789abcdef";
    static const char hex_upper[] = "0123456789ABCDEF";
    const char *hex_digits = uppercase ? hex_upper : hex_lower;
    char tmp[36];
    char *p = tmp + sizeof(tmp);
    if (u == 0) {
        *--p = '0';
    } else {
        while (u > 0) {
            *--p = hex_digits[(unsigned)(u & 0xf)];
            u >>= 4;
        }
    }
    size_t n = (size_t)((tmp + sizeof(tmp)) - p);
    memcpy(__wky_io_buf + __wky_io_pos, p, n);
    __wky_io_pos += n;
}

static void __wky_print_pad_u128_impl(unsigned __int128 u, int neg, int width, char pad_char) {
    if (!__wky_io_inited) __wky_io_init();
    char tmp[48];
    size_t num_sz = __wky_fmt_u128(u, tmp);
    const char *p = tmp + 48 - num_sz;
    int num_len = (int)num_sz;
    int total_len = num_len + neg;
    int pad_len = width > total_len ? width - total_len : 0;
    if ((size_t)total_len + (size_t)pad_len > WKY_IO_BUF_SIZE) {
        if (neg && pad_char == '0') {
            __wky_print_char('-');
            neg = 0;
        }
        while (pad_len > 0) {
            size_t chunk = (size_t)pad_len > WKY_IO_BUF_SIZE ? WKY_IO_BUF_SIZE : (size_t)pad_len;
            __wky_ensure_cap(chunk);
            memset(__wky_io_buf + __wky_io_pos, pad_char, chunk);
            __wky_io_pos += chunk;
            pad_len -= (int)chunk;
        }
        if (neg) __wky_print_char('-');
        __wky_print_str(p, num_len);
        return;
    }
    __wky_ensure_cap((size_t)(total_len + pad_len));
    if (neg && pad_char == '0') {
        __wky_io_buf[__wky_io_pos++] = '-';
        neg = 0;
    }
    memset(__wky_io_buf + __wky_io_pos, pad_char, (size_t)pad_len);
    __wky_io_pos += (size_t)pad_len;
    if (neg) __wky_io_buf[__wky_io_pos++] = '-';
    memcpy(__wky_io_buf + __wky_io_pos, p, (size_t)num_len);
    __wky_io_pos += (size_t)num_len;
}

void __wky_print_pad_u128(unsigned __int128 u, int width, char pad_char) {
    __wky_print_pad_u128_impl(u, 0, width, pad_char);
}

void __wky_print_pad_i128(__int128 v, int width, char pad_char) {
    if (v < 0)
        __wky_print_pad_u128_impl(((unsigned __int128)0) - (unsigned __int128)v, 1, width, pad_char);
    else
        __wky_print_pad_u128_impl((unsigned __int128)v, 0, width, pad_char);
}

static void __wky_print_f64_format(double v, int prec, int fixed) {
    char tmp[64];
    int n = fixed ? snprintf(tmp, sizeof(tmp), "%.*f", prec, v) :
                    snprintf(tmp, sizeof(tmp), "%g", v);
    if (n <= 0) return;
    if ((size_t)n < sizeof(tmp)) {
        __wky_print_str(tmp, n);
        return;
    }
    size_t capacity = (size_t)n + 1;
    char *full = malloc(capacity);
    if (!full) abort();
    int written = fixed ? snprintf(full, capacity, "%.*f", prec, v) :
                          snprintf(full, capacity, "%g", v);
    if (written > 0 && (size_t)written < capacity) __wky_print_str(full, written);
    free(full);
}

void __wky_print_f64_prec(double v, int prec) {
    if (!__wky_io_inited) __wky_io_init();
    if (prec == 2 && v >= -1e14 && v <= 1e14 && v == v) {
        if (v == 0.0) {
            if (signbit(v)) __wky_print_char('-');
            __wky_print_str("0.00", 4);
            return;
        }
        if (v < 0) {
            __wky_print_char('-');
            v = -v;
        }
        uint64_t bits;
        memcpy(&bits, &v, sizeof(bits));
        int exp = (int)((bits >> 52) & 0x7ff) - 1023;
        uint64_t mant = (bits & 0xfffffffffffffull) | (1ull << 52);
        int shift = 52 - exp;
        unsigned __int128 num = (unsigned __int128)mant * 100;
        uint64_t rounded;
        if (shift > 0) {
            if (shift > 120) {
                __wky_print_str("0.00", 4);
                return;
            }
            unsigned __int128 half = ((unsigned __int128)1) << (shift - 1);
            unsigned __int128 rem = num & ((((unsigned __int128)1) << shift) - 1);
            rounded = (uint64_t)(num >> shift);
            if (rem > half) {
                rounded++;
            } else if (rem == half) {
                if (rounded & 1) rounded++;
            }
        } else {
            rounded = (uint64_t)(num << (-shift));
        }
        uint64_t int_p = rounded / 100;
        uint32_t frac_p = (uint32_t)(rounded % 100);
        __wky_print_u64(int_p);
        __wky_print_char('.');
        __wky_ensure_cap(2);
        memcpy(__wky_io_buf + __wky_io_pos, &__wky_digits_2[frac_p * 2], 2);
        __wky_io_pos += 2;
        return;
    }
    __wky_print_f64_format(v, prec, 1);
}

void __wky_print_f64(double v) {
    __wky_print_f64_format(v, 0, 0);
}
