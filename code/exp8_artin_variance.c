/* Experiment 8: short-interval variance of prime sums for the weight-one form f = eta(z)eta(23z).
 *
 * f is the newform of weight 1, level 23 and nebentypus chi_{-23} attached to the 2-dimensional
 * representation of Gal(L/Q) = S3, L the splitting field of x^3 - x - 1; for p != 23,
 * a_p(f) = nu(p) - 1, where nu(p) is the number of roots of x^3 - x - 1 modulo p (2, 0, -1 for the
 * identity, a transposition, a 3-cycle). With Lambda_f(p) = a_p(f) log p at primes (prime powers
 * omitted), we compute
 *   V(h) = sum_{0 <= y <= X - h} ( sum_{y < n <= y + h} Lambda_f(n) )^2
 * for h = 2^j <= min(X/8, 2^26), and print V(h)/(hX) - log X. Non-abelian invisibility
 * (Proposition 2.16) and the square-root form of part (I) predict the diagonal value -1 for h well
 * below X^{1/2}.
 *
 * Segmented: blocks of 2^22 integers are sieved, their Frobenius classes computed in parallel, the
 * partial sums S(t) kept in a ring buffer of 2^27 doubles, and the sums over t for the different h
 * computed in parallel.
 * Usage: exp8_artin_variance X
 */
#define EXP7_NO_MAIN
#include "exp7_frobenius.c"

int main(int argc, char **argv) {
  u64 X = strtoull(argv[1], 0, 10);
  for (int F = 0; F < NF; F++) {
    memset(QRTAB[F], 0, sizeof QRTAB[F]);
    for (int r = 1; r < FQ[F]; r++) QRTAB[F][(r * r) % FQ[F]] = 1;
  }
  base_primes((u64)sqrt((double)X) + 100);
  int nh = 0;
  u64 hs[64];
  for (u64 h = 1; h <= X / 8 && h <= (1ULL << 26); h *= 2) hs[nh++] = h;
  const u64 B = 1ULL << 22, R = 1ULL << 27, MASK = R - 1;
  double *ring = calloc(R, sizeof(double));
  double *lam = malloc(sizeof(double) * B);
  unsigned char *w = malloc(B + 16);
  long double V[64] = {0};
  double S = 0.0, tclass = 0.0, tstream = 0.0;
  for (u64 T0 = 0; T0 <= X; T0 += B) {
    u64 len = (X + 1 - T0 < B) ? X + 1 - T0 : B;
    double c0 = omp_get_wtime();
    sieve_window(w, T0, len);
    #pragma omp parallel for schedule(dynamic, 8192)
    for (u64 j = 0; j < len; j++) {
      lam[j] = 0.0;
      if (!w[j]) continue;
      u64 n = T0 + j;
      int av;
      if (n < 5) av = (n == 2 || n == 3) ? -1 : 0;   /* x^3 - x - 1 has no roots mod 2 or 3 */
      else {
        int c = frob_class(n, 1);
        av = (c < 0) ? 0 : (c == 0 ? 2 : (c == 1 ? 0 : -1));
      }
      if (av) lam[j] = av * log((double)n);
    }
    double c1 = omp_get_wtime();
    for (u64 j = 0; j < len; j++) { S += lam[j]; ring[(T0 + j) & MASK] = S; }
    #pragma omp parallel for schedule(dynamic, 1)
    for (int k = 0; k < nh; k++) {
      u64 h = hs[k];
      u64 tlo = T0 > h ? T0 : h, thi = T0 + len;
      double acc = 0.0;
      for (u64 t = tlo; t < thi; t++) { double d = ring[t & MASK] - ring[(t - h) & MASK]; acc += d * d; }
      V[k] += acc;
    }
    double c2 = omp_get_wtime();
    tclass += c1 - c0; tstream += c2 - c1;
  }
  printf("# exp8_artin_variance X=%llu classes_seconds=%.1f stream_seconds=%.1f bad_sign=%llu bad_order=%llu\n",
         (unsigned long long)X, tclass, tstream, (unsigned long long)g_bad_sign, (unsigned long long)g_bad_order);
  double lX = log((double)X);
  for (int k = 0; k < nh; k++)
    printf("%llu %.6f\n", (unsigned long long)hs[k], (double)(V[k] / ((long double)hs[k] * X)) - lX);
  return 0;
}
