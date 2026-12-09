/* Experiment 6 for large X: short-interval variance of prime sums for an elliptic curve E.
 * Lambda_E(p) = (a_p/sqrt p) log p, Lambda_E(p^2) = (a_p^2/p - 2) log p for p not dividing the
 * conductor (higher powers omitted), as in exp6_degree2_variance.py. Computes
 *   V(h) = sum_{0 <= y <= X - h} ( sum_{y < n <= y + h} Lambda_E(n) )^2
 * and prints V(h)/(hX) - log X, and diag/X - log X with diag = sum Lambda_E(n)^2.
 * a_p is read from cache/ap<label>_<X>.npy (int32, all primes <= X in order; ap_curve.py).
 * Segmented: blocks of 2^22 integers, partial sums in a ring buffer of 2^24 doubles, the sums for
 * the different h computed in parallel.
 * Usage: exp6_variance X file.npy conductor
 */
#define EXP7_NO_MAIN
#include "exp7_frobenius.c"

static int32_t *load_npy(const char *path, u64 *n) {
  FILE *f = fopen(path, "rb");
  if (!f) { perror(path); exit(1); }
  unsigned char hd[10];
  if (fread(hd, 1, 10, f) != 10 || hd[0] != 0x93 || hd[6] != 1) { fprintf(stderr, "bad npy\n"); exit(1); }
  unsigned hl = hd[8] | (hd[9] << 8);
  char *h = malloc(hl + 1);
  if (fread(h, 1, hl, f) != hl) exit(1);
  h[hl] = 0;
  if (!strstr(h, "'<i4'")) { fprintf(stderr, "npy dtype must be <i4: %s\n", h); exit(1); }
  fseek(f, 0, SEEK_END);
  long sz = ftell(f) - 10 - hl;
  *n = (u64)sz / 4;
  int32_t *a = malloc(sz);
  fseek(f, 10 + hl, SEEK_SET);
  if (fread(a, 4, *n, f) != *n) exit(1);
  fclose(f);
  free(h);
  return a;
}

int main(int argc, char **argv) {
  u64 X = strtoull(argv[1], 0, 10);
  u64 na;
  int32_t *A = load_npy(argv[2], &na);
  u64 cond = strtoull(argv[3], 0, 10);
  u64 rX = (u64)sqrt((double)X);
  while (rX * rX > X) rX--;
  while ((rX + 1) * (rX + 1) <= X) rX++;
  base_primes(rX + 100);
  /* prime squares: values at n = p^2 */
  u64 nsq = 0, *sqn = malloc(sizeof(u64) * 200000);
  double *sqv = malloc(sizeof(double) * 200000);
  {
    unsigned char *w = malloc(rX + 16);
    sieve_window(w, 0, rX + 1);
    u64 k = 0;
    for (u64 p = 0; p <= rX; p++) {
      if (!w[p]) continue;
      double ap = A[k++];
      if (cond % p == 0) continue;
      sqn[nsq] = p * p;
      sqv[nsq] = (ap * ap / (double)p - 2.0) * log((double)p);
      nsq++;
    }
    free(w);
  }
  u64 hs[32];
  int nh = 0;
  u64 hl[] = {10, 30, 100, 300, 1000, 3000, 10000, 30000, 100000, 300000, 1000000, 3000000, 10000000};
  for (int i = 0; i < 13; i++) if (hl[i] <= X / 8) hs[nh++] = hl[i];
  const u64 B = 1ULL << 22, R = 1ULL << 24, MASK = R - 1;
  double *ring = calloc(R, sizeof(double));
  double *lam = malloc(sizeof(double) * B);
  unsigned char *w = malloc(B + 16);
  long double V[32] = {0}, diag = 0;
  double S = 0.0;
  u64 idx = 0, isq = 0;
  for (u64 T0 = 0; T0 <= X; T0 += B) {
    u64 len = (X + 1 - T0 < B) ? X + 1 - T0 : B;
    sieve_window(w, T0, len);
    for (u64 j = 0; j < len; j++) {
      lam[j] = 0.0;
      if (w[j]) {
        u64 n = T0 + j;
        if (idx >= na) { fprintf(stderr, "a_p file too short\n"); return 1; }
        double ap = A[idx++];
        lam[j] = ap / sqrt((double)n) * log((double)n);
      }
    }
    while (isq < nsq && sqn[isq] < T0 + len) { lam[sqn[isq] - T0] += sqv[isq]; isq++; }
    for (u64 j = 0; j < len; j++) { S += lam[j]; ring[(T0 + j) & MASK] = S; diag += (long double)lam[j] * lam[j]; }
    #pragma omp parallel for schedule(dynamic, 1)
    for (int k = 0; k < nh; k++) {
      u64 h = hs[k];
      u64 tlo = T0 > h ? T0 : h, thi = T0 + len;
      double acc = 0.0;
      for (u64 t = tlo; t < thi; t++) { double d = ring[t & MASK] - ring[(t - h) & MASK]; acc += d * d; }
      V[k] += acc;
    }
  }
  if (idx != na) { fprintf(stderr, "used %llu of %llu a_p\n", (unsigned long long)idx, (unsigned long long)na); return 1; }
  double lX = log((double)X);
  printf("# exp6_variance X=%llu file=%s conductor=%llu primes=%llu\n", (unsigned long long)X, argv[2],
         (unsigned long long)cond, (unsigned long long)na);
  printf("diag %.6f\n", (double)(diag / X) - lX);
  for (int k = 0; k < nh; k++)
    printf("%llu %.6f\n", (unsigned long long)hs[k], (double)(V[k] / ((long double)hs[k] * X)) - lX);
  return 0;
}
