/* differential test build: read packed states on stdin, print successors */
#define main disabled_main
#include "search4.c"
#undef main
int main(void) {
    init_tables();
    unsigned long long s;
    uint64_t out[64];
    while (scanf("%llu", &s) == 1) {
        int cnt = successors((uint64_t)s, out);
        printf("%d", cnt);
        for (int i = 0; i < (cnt < 0 ? 0 : cnt); i++)
            printf(" %llu", (unsigned long long)out[i]);
        printf("\n");
    }
    return 0;
}
