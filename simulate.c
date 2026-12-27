/* Independent flat starts. One terminal observation per run. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

static uint64_t state = 20261227;
static uint32_t draw(void) { /* High half of SplitMix64. */
    uint64_t z = (state += UINT64_C(0x9e3779b97f4a7c15));
    z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
    return (uint32_t)((z ^ (z >> 31)) >> 32);
}

static unsigned trial(unsigned n) {
    unsigned x[256] = {0};
    uint32_t marks = 2*n, skip = (uint32_t)(-marks) % marks;
    for (unsigned k = 0; k < n*n*n; ++k) {
        /* Rejection makes the accepted range a multiple of 2n. */
        uint32_t r;
        do r = draw(); while (r < skip);
        unsigned mark = r % marks, i = mark / 2, j = (i+1 == n ? 0 : i+1);
        unsigned v = x[i] < x[j] || (x[i] == x[j] && !(mark & 1)) ? i : j;
        ++x[v];
    }
    unsigned lo = x[0], hi = x[0], total = 0;
    for (unsigned i = 0; i < n; ++i) {
        if (lo > x[i]) lo = x[i];
        if (hi < x[i]) hi = x[i];
        total += x[i];
    }
    if (total != n*n*n) return UINT32_MAX;
    return hi-lo;
}

int main(void) {
    const unsigned sizes[] = {3,4,5,6,8,12,16,24,32,48,64,96,128,192,256};
    puts("n,runs,sum_gap,sum_squared_gap");
    for (unsigned i = 0; i < sizeof sizes / sizeof *sizes; ++i) {
        unsigned n = sizes[i];
        unsigned runs = n <= 16 ? 16384 : n <= 32 ? 4096 : n <= 48 ? 2048 :
                        n <= 64 ? 1024 : n <= 96 ? 512 : n <= 128 ? 256 :
                        n <= 192 ? 128 : 96;
        uint64_t sum = 0, squares = 0;
        for (unsigned j = 0; j < runs; ++j) {
            uint64_t gap = trial(n);
            if (gap > n*n*n) return 1;
            sum += gap;
            squares += gap*gap;
        }
        printf("%u,%u,%" PRIu64 ",%" PRIu64 "\n", n, runs, sum, squares);
        fflush(stdout);
    }
    return ferror(stdout) != 0;
}
