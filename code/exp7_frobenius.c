/* Experiment 7: Frobenius classes of S3- and S4-fields along prime patterns.
 *
 * For every prime p <= X that is the first member of one of the patterns
 *   twin (p,p+2), cousin (p,p+4), sexy (p,p+6), Sophie Germain (p,2p+1), triplet (p,p+2,p+6),
 * we compute the Frobenius class of each member in the splitting field of
 *   F0: x^3 - x^2 + x + 1   (disc -44;  2-division field of 11a1: root <=> a_p(11a1) even)
 *   F1: x^3 - x - 1         (disc -23;  tau(p) mod 23; split <=> p = x^2 + 23 y^2)
 *   F2: x^3 - 2             (disc -108; root <=> 2 is a cube mod p; split <=> p = x^2 + 27 y^2)
 *   F3: x^3 + x + 1         (disc -31;  split <=> p = x^2 + 31 y^2)
 *   F4: x^4 - x - 1         (disc -283; Galois group S4)
 * The class is computed from the Frobenius sigma: a(x) -> a(x)^p = a(h), h = x^p mod f, by testing
 * sigma^k(x) = x (the order of Frobenius) and, for S4 elements of order 2, the number of roots.
 * The class therefore does not use the discriminant; the sign of the class is compared with the
 * Legendre symbol (D/p) as an independent check of Stickelberger's theorem (FD1).
 *
 * Output: cumulative counts of class tuples at checkpoints x = 1, 2, 5 * 10^k.
 * Usage: exp7_frobenius X [W]     (W = segment length, default 10^7; X a multiple of W)
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>

typedef uint64_t u64;
typedef int64_t i64;
typedef unsigned __int128 u128;

/* ---------------- Montgomery arithmetic modulo an odd n < 2^63 ---------------- */
typedef struct { u64 n, ninv, r2, one; } Mont;
static inline u64 mredc(u128 t, const Mont *M) {
  u64 m = (u64)t * M->ninv;
  u128 u = t + (u128)m * M->n;
  u64 r = (u64)(u >> 64);
  return r >= M->n ? r - M->n : r;
}
static inline u64 mmul(u64 a, u64 b, const Mont *M) { return mredc((u128)a * b, M); }
static inline u64 madd(u64 a, u64 b, const Mont *M) { u64 s = a + b; return s >= M->n ? s - M->n : s; }
static inline u64 msub(u64 a, u64 b, const Mont *M) { return a >= b ? a - b : a + M->n - b; }
static void mont_init(Mont *M, u64 n) {
  M->n = n;
  u64 inv = n;
  for (int i = 0; i < 6; i++) inv *= 2 - n * inv;
  M->ninv = (u64)0 - inv;
  u64 r1 = (u64)((((u128)1) << 64) % n);
  M->one = r1;
  M->r2 = (u64)(((u128)r1 * r1) % n);
}
static inline u64 mto(i64 a, const Mont *M) {
  i64 r = a % (i64)M->n;
  if (r < 0) r += (i64)M->n;
  return mmul((u64)r, M->r2, M);
}
static u64 mpow(u64 a, u64 e, const Mont *M) {
  u64 r = M->one;
  while (e) { if (e & 1) r = mmul(r, a, M); a = mmul(a, a, M); e >>= 1; }
  return r;
}

/* ---------------- polynomials modulo a monic f of degree d (3 or 4) ---------------- */
typedef struct { int d; u64 f[4]; } PolyMod; /* f = x^d + sum_j f[j] x^j, Montgomery form */
static inline void pmul(const u64 *a, const u64 *b, u64 *out, const PolyMod *P, const Mont *M) {
  int d = P->d;
  u64 t[8] = {0};
  for (int i = 0; i < d; i++)
    for (int j = 0; j < d; j++) t[i + j] = madd(t[i + j], mmul(a[i], b[j], M), M);
  for (int k = 2 * d - 2; k >= d; k--) {
    u64 c = t[k];
    if (!c) continue;
    for (int j = 0; j < d; j++) t[k - d + j] = msub(t[k - d + j], mmul(c, P->f[j], M), M);
  }
  for (int i = 0; i < d; i++) out[i] = t[i];
}
static inline void pmulx(u64 *a, const PolyMod *P, const Mont *M) {
  int d = P->d;
  u64 top = a[d - 1];
  for (int i = d - 1; i > 0; i--) a[i] = a[i - 1];
  a[0] = 0;
  for (int j = 0; j < d; j++) a[j] = msub(a[j], mmul(top, P->f[j], M), M);
}
static void ppowx(u64 e, u64 *out, const PolyMod *P, const Mont *M) { /* x^e mod f */
  int d = P->d;
  u64 r[4] = {0};
  r[0] = M->one;
  int top = 63 - __builtin_clzll(e);
  for (int b = top; b >= 0; b--) {
    u64 s[4];
    pmul(r, r, s, P, M);
    memcpy(r, s, sizeof(u64) * d);
    if ((e >> b) & 1) pmulx(r, P, M);
  }
  memcpy(out, r, sizeof(u64) * d);
}
static void pcompose(const u64 *a, const u64 *h, u64 *out, const PolyMod *P, const Mont *M) {
  int d = P->d; /* out = a(h) mod f */
  u64 r[4] = {0};
  r[0] = a[d - 1];
  for (int i = d - 2; i >= 0; i--) {
    u64 s[4];
    pmul(r, h, s, P, M);
    memcpy(r, s, sizeof(u64) * d);
    r[0] = madd(r[0], a[i], M);
  }
  memcpy(out, r, sizeof(u64) * d);
}
static inline int pis_x(const u64 *a, int d, const Mont *M) {
  if (a[1] != M->one || a[0] != 0) return 0;
  for (int i = 2; i < d; i++) if (a[i]) return 0;
  return 1;
}
/* degree of gcd(f, g) for deg g < d, g != 0 (Montgomery form, f monic of degree d) */
static int pgcd_deg(const PolyMod *P, const u64 *g, const Mont *M) {
  u64 A[5], B[5];
  int da = P->d, db = -1;
  for (int j = 0; j < P->d; j++) A[j] = P->f[j];
  A[P->d] = M->one;
  for (int j = 0; j < P->d; j++) { B[j] = g[j]; if (g[j]) db = j; }
  if (db < 0) return P->d;
  while (db >= 0) {
    /* A <- A mod B */
    u64 inv = mpow(B[db], M->n - 2, M);
    while (da >= db) {
      u64 c = mmul(A[da], inv, M);
      for (int j = 0; j <= db; j++) A[da - db + j] = msub(A[da - db + j], mmul(c, B[j], M), M);
      while (da >= 0 && A[da] == 0) da--;
      if (da < 0) break;
    }
    /* swap */
    u64 T[5]; memcpy(T, A, sizeof T); memcpy(A, B, sizeof T); memcpy(B, T, sizeof T);
    int t = da; da = db; db = t;
  }
  return da;
}

/* ---------------- the fields ---------------- */
#define NF 5
static const int FD[NF] = {3, 3, 3, 3, 4};
static const i64 FC[NF][4] = {{1, 1, -1, 0}, {-1, -1, 0, 0}, {-2, 0, 0, 0}, {1, 1, 0, 0}, {-1, -1, 0, 0}};
static const int FQ[NF] = {11, 23, 3, 31, 283};   /* (D/p) = (p/q) */
static const int FBAD[NF][2] = {{2, 11}, {23, 23}, {2, 3}, {31, 31}, {283, 283}};
/* classes: cubic 0 = e, 1 = transposition, 2 = 3-cycle;
 *          quartic 0 = e, 1 = (2,1,1), 2 = (2,2), 3 = (3,1), 4 = (4) */
static const int CSIGN[NF][5] = {{1, -1, 1, 0, 0}, {1, -1, 1, 0, 0}, {1, -1, 1, 0, 0}, {1, -1, 1, 0, 0}, {1, -1, 1, 1, -1}};
static unsigned char QRTAB[NF][300];

static u64 g_bad_sign = 0, g_bad_order = 0;

/* class of p in field F, or -1 if p is excluded */
static int frob_class(u64 p, int F) {
  if (p == (u64)FBAD[F][0] || p == (u64)FBAD[F][1] || p < 5) return -1;
  Mont M; mont_init(&M, p);
  PolyMod P; P.d = FD[F];
  for (int j = 0; j < P.d; j++) P.f[j] = mto(FC[F][j], &M);
  u64 h[4], h2[4], h3[4], h4[4];
  ppowx(p, h, &P, &M);
  int cls;
  if (pis_x(h, P.d, &M)) cls = 0;
  else {
    pcompose(h, h, h2, &P, &M);
    if (P.d == 3) {
      if (pis_x(h2, 3, &M)) cls = 1;
      else {
        pcompose(h2, h, h3, &P, &M);
        if (!pis_x(h3, 3, &M)) {
          #pragma omp atomic
          g_bad_order++;
        }
        cls = 2;
      }
    } else {
      if (pis_x(h2, 4, &M)) {
        u64 g[4];
        for (int j = 0; j < 4; j++) g[j] = h[j];
        g[1] = msub(g[1], M.one, &M);
        int r = pgcd_deg(&P, g, &M); /* number of roots in F_p */
        cls = (r == 2) ? 1 : 2;
        if (r != 2 && r != 0) {
          #pragma omp atomic
          g_bad_order++;
        }
      } else {
        pcompose(h2, h, h3, &P, &M);
        if (pis_x(h3, 4, &M)) cls = 3;
        else {
          pcompose(h3, h, h4, &P, &M);
          if (!pis_x(h4, 4, &M)) {
            #pragma omp atomic
            g_bad_order++;
          }
          cls = 4;
        }
      }
    }
  }
  int leg = QRTAB[F][p % FQ[F]] ? 1 : -1;
  if (CSIGN[F][cls] != leg) {
    #pragma omp atomic
    g_bad_sign++;
  }
  return cls;
}

/* ---------------- sieve ---------------- */
static u64 *bp; static int nbp;
static void base_primes(u64 B) {
  char *s = calloc(B + 1, 1);
  nbp = 0;
  bp = malloc(sizeof(u64) * (B / 2 + 10));
  for (u64 i = 2; i <= B; i++) if (!s[i]) { bp[nbp++] = i; for (u64 j = i * i; j <= B; j += i) s[j] = 1; }
  free(s);
}
static void sieve_window(unsigned char *w, u64 lo, u64 len) { /* w[i] = 1 iff lo+i prime */
  memset(w, 1, len);
  for (u64 i = 0; i < len && lo + i < 2; i++) w[i] = 0;
  u64 hi = lo + len;
  for (int k = 0; k < nbp; k++) {
    u64 q = bp[k];
    if (q * q >= hi) break;
    u64 st = (lo + q - 1) / q * q;
    if (st < q * q) st = q * q;
    for (u64 j = st; j < hi; j += q) w[j - lo] = 0;
  }
}

#define NP 5 /* patterns: 0 twin, 1 cousin, 2 sexy, 3 Sophie Germain, 4 triplet */
#define NC 125
typedef struct { u64 cnt[NP][NF][NC]; u64 tot[NP]; } Acc;

#ifndef EXP7_NO_MAIN
int main(int argc, char **argv) {
  u64 X = argc > 1 ? strtoull(argv[1], 0, 10) : 1000000000ULL;
  u64 W = argc > 2 ? strtoull(argv[2], 0, 10) : 10000000ULL;
  if (X % W) { fprintf(stderr, "X must be a multiple of W\n"); return 1; }
  for (int F = 0; F < NF; F++) {
    memset(QRTAB[F], 0, sizeof QRTAB[F]);
    for (int r = 1; r < FQ[F]; r++) QRTAB[F][(r * r) % FQ[F]] = 1;
  }
  base_primes((u64)sqrt(2.0 * (double)X) + 100);
  u64 nseg = X / W;
  Acc *acc = calloc(nseg, sizeof(Acc));
  int nth = omp_get_max_threads();
  unsigned char **w1 = malloc(sizeof(void *) * nth), **w2 = malloc(sizeof(void *) * nth);
  for (int t = 0; t < nth; t++) { w1[t] = malloc(W + 16); w2[t] = malloc(2 * W + 16); }
  double t0 = omp_get_wtime();
  #pragma omp parallel for schedule(dynamic, 1)
  for (u64 s = 0; s < nseg; s++) {
    int t = omp_get_thread_num();
    u64 L = s * W;
    unsigned char *a = w1[t], *b = w2[t];
    sieve_window(a, L, W + 16);
    sieve_window(b, 2 * L, 2 * W + 16);
    Acc *A = &acc[s];
    for (u64 i = 0; i < W; i++) {
      if (!a[i]) continue;
      u64 p = L + i;
      if (p < 5) continue;
      int tw = a[i + 2], co = a[i + 4], se = a[i + 6], sg = b[2 * i + 1], tr = tw && se;
      if (!(tw || co || se || sg)) continue;
      int c0[NF], c2[NF], c4[NF], c6[NF], cg[NF];
      for (int F = 0; F < NF; F++) {
        c0[F] = frob_class(p, F);
        c2[F] = tw ? frob_class(p + 2, F) : -2;
        c4[F] = co ? frob_class(p + 4, F) : -2;
        c6[F] = se ? frob_class(p + 6, F) : -2;
        cg[F] = sg ? frob_class(2 * p + 1, F) : -2;
      }
      if (tw) A->tot[0]++;
      if (co) A->tot[1]++;
      if (se) A->tot[2]++;
      if (sg) A->tot[3]++;
      if (tr) A->tot[4]++;
      for (int F = 0; F < NF; F++) {
        if (c0[F] < 0) continue;
        if (tw && c2[F] >= 0) A->cnt[0][F][c0[F] * 5 + c2[F]]++;
        if (co && c4[F] >= 0) A->cnt[1][F][c0[F] * 5 + c4[F]]++;
        if (se && c6[F] >= 0) A->cnt[2][F][c0[F] * 5 + c6[F]]++;
        if (sg && cg[F] >= 0) A->cnt[3][F][c0[F] * 5 + cg[F]]++;
        if (tr && c2[F] >= 0 && c6[F] >= 0) A->cnt[4][F][c0[F] * 25 + c2[F] * 5 + c6[F]]++;
      }
    }
  }
  double t1 = omp_get_wtime();
  /* cumulative output at checkpoints 1,2,5 * 10^k */
  Acc cum; memset(&cum, 0, sizeof cum);
  printf("# exp7_frobenius X=%llu W=%llu threads=%d seconds=%.1f bad_sign=%llu bad_order=%llu\n",
         (unsigned long long)X, (unsigned long long)W, nth, t1 - t0,
         (unsigned long long)g_bad_sign, (unsigned long long)g_bad_order);
  for (u64 s = 0; s < nseg; s++) {
    for (int P = 0; P < NP; P++) {
      cum.tot[P] += acc[s].tot[P];
      for (int F = 0; F < NF; F++) for (int c = 0; c < NC; c++) cum.cnt[P][F][c] += acc[s].cnt[P][F][c];
    }
    u64 x = (s + 1) * W;
    u64 m = x; while (m % 10 == 0) m /= 10;
    if (m == 1 || m == 2 || m == 5) {
      for (int P = 0; P < NP; P++) {
        printf("T %llu %d %llu\n", (unsigned long long)x, P, (unsigned long long)cum.tot[P]);
        for (int F = 0; F < NF; F++) {
          printf("C %llu %d %d", (unsigned long long)x, P, F);
          for (int c = 0; c < NC; c++) printf(" %llu", (unsigned long long)cum.cnt[P][F][c]);
          printf("\n");
        }
      }
    }
  }
  return 0;
}
#endif
