/* rj_any_input on one input: a compressed block whose 70,000 literals are split between dst and the context and whose Huffman
 * table does not decode, into a capacity of 100,000 */
#include <stddef.h>
#include <stdint.h>
static const uint8_t F[] = { 0x28, 0xB5, 0x2F, 0xFD, 0x00, 0x38, 0x6D, 0x00, 0x00, 0x0E, 0x17, 0x11, 0x02, 0x00,
                             0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF };
static int k;
size_t nondet_size(void) { return k++ == 0 ? sizeof F : 100000; }
void nondet_bytes(uint8_t* b, size_t n) { size_t i; for (i = 0; i < n; i++) b[i] = F[i]; }
uint8_t nondet_u8(void) { return 0; }
uint32_t nondet_u32(void) { return 0; }
