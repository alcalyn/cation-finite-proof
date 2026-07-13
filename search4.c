/* Exhaustive DFS over the reachable state graph of 4x4 Cation.
 * Detects any reachable cycle (back-edge to a state on the DFS stack),
 * or certifies the graph acyclic => every 4x4 game is finite.
 *
 * State packing (39 bits):
 *   bits  0..31 : board, 2 bits per point (0 empty, 1 black, 2 white)
 *   bits 32..36 : last placement point + 1  (0 = none)
 *   bit  37     : last move completed a crosscut
 *   bit  38     : side to move (0 = black, 1 = white)
 *
 * Rules: see cation.py. Removal sets contain exactly one of the two enemy
 * stones of each completed crosscut (=> size 1 or 2).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define N 16
#define SIDE 4

/* squares as point indices: [sq][4] = TL,TR,BL,BR */
static int SQ[9][4];
static int NSQ;
/* for each point, list of (diag, o1, o2) for squares containing it */
static int PS[N][4][3];
static int NPS[N];
/* orthogonal neighbor masks for flood fill */
static uint32_t NBR[N];

static inline int get(uint64_t s, int p) { return (s >> (2 * p)) & 3; }
static inline uint64_t setpt(uint64_t s, int p, int v) {
    return (s & ~(3ULL << (2 * p))) | ((uint64_t)v << (2 * p));
}
static inline int tomove(uint64_t s) { return (s >> 38) & 1 ? 2 : 1; }
static inline int lastpt(uint64_t s) { return (int)((s >> 32) & 31) - 1; }
static inline int lastcap(uint64_t s) { return (s >> 37) & 1; }

static void init_tables(void) {
    NSQ = 0;
    for (int r = 0; r < SIDE - 1; r++)
        for (int c = 0; c < SIDE - 1; c++) {
            int a = r * SIDE + c, b = a + 1, d = a + SIDE, e = a + SIDE + 1;
            SQ[NSQ][0] = a; SQ[NSQ][1] = b; SQ[NSQ][2] = d; SQ[NSQ][3] = e;
            NSQ++;
        }
    memset(NPS, 0, sizeof NPS);
    for (int i = 0; i < NSQ; i++) {
        int a = SQ[i][0], b = SQ[i][1], d = SQ[i][2], e = SQ[i][3];
        int quad[4][4] = {{a,e,b,d},{e,a,b,d},{b,d,a,e},{d,b,a,e}};
        for (int k = 0; k < 4; k++) {
            int p = quad[k][0];
            PS[p][NPS[p]][0] = quad[k][1];
            PS[p][NPS[p]][1] = quad[k][2];
            PS[p][NPS[p]][2] = quad[k][3];
            NPS[p]++;
        }
    }
    for (int p = 0; p < N; p++) {
        int r = p / SIDE, c = p % SIDE; uint32_t m = 0;
        if (r > 0) m |= 1u << (p - SIDE);
        if (r < SIDE - 1) m |= 1u << (p + SIDE);
        if (c > 0) m |= 1u << (p - 1);
        if (c < SIDE - 1) m |= 1u << (p + 1);
        NBR[p] = m;
    }
}

/* does color connect its two edges? */
static int wins(uint64_t s, int color) {
    uint32_t stones = 0;
    for (int p = 0; p < N; p++) if (get(s, p) == color) stones |= 1u << p;
    uint32_t start, goal;
    if (color == 1) { start = stones & 0xF; goal = 0xF000; }
    else {
        uint32_t left = 0x1111, right = 0x8888;
        start = stones & left; goal = right;
    }
    uint32_t reach = start, prev = 0;
    while (reach != prev) {
        prev = reach;
        uint32_t frontier = reach;
        for (int p = 0; p < N; p++)
            if (frontier & (1u << p)) reach |= NBR[p] & stones;
    }
    return (reach & goal) != 0;
}

/* generate successors of s into out[]; returns count; -1 => terminal.
 * If no placement is legal, the single successor is the skip state. */
static int successors(uint64_t s, uint64_t *out) {
    int mover = tomove(s), opp = 3 - mover;
    int lp = lastpt(s), lc = lastcap(s);
    /* terminal? previous mover connected */
    if (lp >= 0 && wins(s, opp)) return -1;
    int cnt = 0;
    for (int p = 0; p < N; p++) {
        if (get(s, p) != 0) continue;
        /* completed crosscuts: squares (diag,o1,o2) with diag=mover, o=opp */
        int pairs[4][2]; int ncc = 0, banned = 0;
        for (int k = 0; k < NPS[p]; k++) {
            int dg = PS[p][k][0], o1 = PS[p][k][1], o2 = PS[p][k][2];
            if (get(s, dg) == mover && get(s, o1) == opp && get(s, o2) == opp) {
                pairs[ncc][0] = o1; pairs[ncc][1] = o2; ncc++;
                if (o1 == lp || o2 == lp) banned = 1;
            }
        }
        uint64_t base = setpt(s, p, mover);
        base &= ~(0x3FULL << 32);
        base |= ((uint64_t)(p + 1)) << 32;
        base ^= (1ULL << 38); /* flip side */
        if (ncc == 0) { out[cnt++] = base; continue; }
        if (lc || banned) continue; /* completing while banned: illegal */
        /* enumerate removal sets: subsets of involved points with exactly
         * one stone from each completed crosscut's enemy pair */
        int univ[4], nu = 0;
        for (int i = 0; i < ncc; i++)
            for (int j = 0; j < 2; j++) {
                int q = pairs[i][j]; int seen = 0;
                for (int t = 0; t < nu; t++) if (univ[t] == q) seen = 1;
                if (!seen) univ[nu++] = q;
            }
        for (int mask = 1; mask < (1 << nu); mask++) {
            int ok = 1;
            for (int i = 0; i < ncc && ok; i++) {
                int hits = 0;
                for (int t = 0; t < nu; t++)
                    if (mask & (1 << t))
                        if (univ[t] == pairs[i][0] || univ[t] == pairs[i][1]) hits++;
                if (hits != 1) ok = 0;
            }
            /* also removed stones must lie in some completed crosscut: all
             * univ points do by construction */
            if (!ok) continue;
            uint64_t t2 = base | (1ULL << 37);
            for (int t = 0; t < nu; t++)
                if (mask & (1 << t)) t2 = setpt(t2, univ[t], 0);
            out[cnt++] = t2;
        }
    }
    if (cnt == 0) {
        /* skip: same board, clear last-move info, flip side */
        uint64_t t2 = s & 0xFFFFFFFFULL; /* board only */
        t2 |= (s ^ (1ULL << 38)) & (1ULL << 38);
        out[cnt++] = t2;
    }
    return cnt;
}

/* ---- open addressing hash table: key -> 2-bit color (1 gray, 2 black) ---- */
static uint64_t *tab;      /* entries: key<<2 | color; 0 = empty slot */
static uint64_t tabsize, tabused;

static inline uint64_t hash64(uint64_t x) {
    x ^= x >> 33; x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL;
    x ^= x >> 33; return x;
}
static void tab_init(uint64_t size) {
    tabsize = size; tabused = 0;
    tab = calloc(tabsize, sizeof(uint64_t));
    if (!tab) { fprintf(stderr, "alloc failed\n"); exit(1); }
}
static void tab_grow(void);
static inline uint64_t *tab_slot(uint64_t key) {
    uint64_t i = hash64(key) & (tabsize - 1);
    while (tab[i] && (tab[i] >> 2) != key) i = (i + 1) & (tabsize - 1);
    return &tab[i];
}
static inline int tab_get(uint64_t key) {
    uint64_t *s = tab_slot(key);
    return *s ? (int)(*s & 3) : 0;
}
static inline void tab_set(uint64_t key, int color) {
    uint64_t *s = tab_slot(key);
    if (!*s) { tabused++; if (tabused * 10 > tabsize * 7) { tab_grow(); s = tab_slot(key); if (!*s) {} } }
    /* after growth, recompute slot (done above); set */
    *s = (key << 2) | (uint64_t)color;
}
static void tab_grow(void) {
    uint64_t oldsize = tabsize; uint64_t *old = tab;
    tab_init(tabsize * 2);
    for (uint64_t i = 0; i < oldsize; i++)
        if (old[i]) {
            uint64_t key = old[i] >> 2;
            uint64_t *s = tab_slot(key);
            *s = old[i]; tabused++;
        }
    free(old);
    fprintf(stderr, "  [table grown to %llu entries]\n",
            (unsigned long long)tabsize);
}

/* ---- iterative DFS ---- */
typedef struct { uint64_t state; int next; } Frame;

int main(void) {
    init_tables();
    tab_init(1ULL << 26);
    uint64_t maxstack = 1 << 20;
    Frame *stack = malloc(maxstack * sizeof(Frame));
    uint64_t *succbuf = malloc(64 * sizeof(uint64_t));
    uint64_t root = 0; /* empty board, black to move, no last */
    stack[0].state = root; stack[0].next = 0;
    uint64_t sp = 1, visited = 1, maxdepth = 1;
    tab_set(root, 1);
    uint64_t out[64];
    while (sp > 0) {
        Frame *f = &stack[sp - 1];
        int cnt = successors(f->state, out);
        if (cnt < 0) cnt = 0;
        int advanced = 0;
        for (int i = f->next; i < cnt; i++) {
            uint64_t nx = out[i];
            int col = tab_get(nx);
            if (col == 1) {
                printf("CYCLE FOUND! dumping stack + entry state\n");
                FILE *fp = fopen("cycle4_path.txt", "w");
                for (uint64_t k = 0; k < sp; k++)
                    fprintf(fp, "%llu\n", (unsigned long long)stack[k].state);
                fprintf(fp, "%llu\n", (unsigned long long)nx);
                fclose(fp);
                printf("visited=%llu\n", (unsigned long long)visited);
                return 0;
            }
            if (col == 0) {
                f->next = i + 1;
                tab_set(nx, 1);
                if (sp >= maxstack) { fprintf(stderr, "stack overflow\n"); exit(1); }
                stack[sp].state = nx; stack[sp].next = 0; sp++;
                visited++;
                if (sp > maxdepth) maxdepth = sp;
                if (visited % 20000000 == 0)
                    fprintf(stderr, "  ... %llu states, depth %llu\n",
                            (unsigned long long)visited, (unsigned long long)sp);
                advanced = 1;
                break;
            }
        }
        if (!advanced) { tab_set(f->state, 2); sp--; }
    }
    printf("4x4: ACYCLIC — %llu reachable states, max DFS depth %llu\n",
           (unsigned long long)visited, (unsigned long long)maxdepth);
    return 0;
}
