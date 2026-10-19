#ifndef STILL_SHA256_H
#define STILL_SHA256_H

#include <stddef.h>

void still_sha256_hex(const unsigned char *data, size_t length, char out_hex[65]);

#endif
