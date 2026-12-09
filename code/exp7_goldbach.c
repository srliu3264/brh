/* Experiment 7, Goldbach part: Frobenius classes of S3-fields along Goldbach pairs N = p + q.
 * Reuses the class computation of exp7_frobenius.c (fields F0 = x^3-x^2+x+1, F1 = x^3-x-1,
 * F2 = x^3-2). For each even N in the list, counts ordered pairs (p, q), p + q = N, p, q >= 5
 * prime, and the joint Frobenius classes of (p, q) in each field.
 * Usage: exp7_goldbach Nmax N1 N2 ...   (the table is extended to max(Nmax, N_i))
 * Also prints "P X F c count": the number of primes 5 <= n <= X in class c of field F, X = k*10^9,
 * and "V ..." lines with the null-model covariances of pooled Goldbach counts (see below).
 */
#define EXP7_NO_MAIN
#include "exp7_frobenius.c"

int main(int argc, char **argv) {
  u64 Nmax = strtoull(argv[1], 0, 10);
  int nN = argc - 2;
  u64 *Ns = malloc(sizeof(u64) * nN);
  for (int i = 0; i < nN; i++) {
    Ns[i] = strtoull(argv[i + 2], 0, 10);
    if (Ns[i] > Nmax) Nmax = Ns[i]; /* the class table must cover every N */
  }
  for (int F = 0; F < NF; F++) {
    memset(QRTAB[F], 0, sizeof QRTAB[F]);
    for (int r = 1; r < FQ[F]; r++) QRTAB[F][(r * r) % FQ[F]] = 1;
  }
  base_primes((u64)sqrt((double)Nmax) + 100);
  /* byte per odd n = 2i+1: bit 7 prime; bits 2F..2F+1 class in field F (3 = excluded) */
  u64 len = Nmax / 2 + 1;
  unsigned char *T = calloc(len, 1);
  u64 W = 10000000ULL;
  double t0 = omp_get_wtime();
  #pragma omp parallel
  {
    unsigned char *w = malloc(W + 16);
    #pragma omp for schedule(dynamic, 1)
    for (u64 L = 0; L <= Nmax; L += W) {
      sieve_window(w, L, W);
      for (u64 j = 0; j < W; j++) {
        u64 n = L + j;
        if (n > Nmax || !(n & 1) || !w[j]) continue;
        unsigned char b = 0x80;
        for (int F = 0; F < 3; F++) {
          int c = frob_class(n, F);
          b |= (unsigned char)((c < 0 ? 3 : c) << (2 * F));
        }
        T[n / 2] = b;
      }
    }
    free(w);
  }
  double t1 = omp_get_wtime();
  printf("# exp7_goldbach Nmax=%llu classes_seconds=%.1f bad_sign=%llu bad_order=%llu\n",
         (unsigned long long)Nmax, t1 - t0, (unsigned long long)g_bad_sign, (unsigned long long)g_bad_order);
  /* class counts of all primes 5 <= n <= X at X = 10^9, 2*10^9, ...: "P X F c count" (c = 3: excluded) */
  for (u64 X = 1000000000ULL; X <= Nmax; X += 1000000000ULL) {
    u64 pc[3][4] = {{0}};
    #pragma omp parallel
    {
      u64 loc[3][4] = {{0}};
      #pragma omp for schedule(static)
      for (u64 i = 2; i <= X / 2; i++) { /* n = 2i+1 >= 5 */
        unsigned char b = T[i];
        if (!(b & 0x80) || 2 * i + 1 > X) continue;
        for (int F = 0; F < 3; F++) loc[F][(b >> (2 * F)) & 3]++;
      }
      #pragma omp critical
      for (int F = 0; F < 3; F++) for (int c = 0; c < 4; c++) pc[F][c] += loc[F][c];
    }
    for (int F = 0; F < 3; F++) for (int c = 0; c < 4; c++)
      printf("P %llu %d %d %llu\n", (unsigned long long)X, F, c, (unsigned long long)pc[F][c]);
  }
  u64 (*cnt)[3][16] = calloc(nN, sizeof *cnt);
  u64 *tot = calloc(nN, sizeof(u64));
  #pragma omp parallel for schedule(dynamic, 1)
  for (int k = 0; k < nN; k++) {
    u64 N = Ns[k];
    for (u64 p = 5; p + 5 <= N; p += 2) {
      unsigned char a = T[p / 2], b = T[(N - p) / 2];
      if (!(a & 0x80) || !(b & 0x80)) continue;
      tot[k]++;
      for (int F = 0; F < 3; F++) {
        int ca = (a >> (2 * F)) & 3, cb = (b >> (2 * F)) & 3;
        if (ca == 3 || cb == 3) continue;
        cnt[k][F][ca * 4 + cb]++;
      }
    }
  }
  /* Null-model covariances from shared primes. Windows are maximal runs of the list in which
   * consecutive N differ by 2. For a prime a, a residue (sign +1) in field F, and a group g of N in
   * the window ((N/q_F) = 0, +1, -1), let K (resp. M) be the number of N in the group for which
   * N - a is a prime >= 5 of sign +1 (resp. -1) in F. Print
   *   "V N_first F g A1 B"  with  A1 = sum K(K-1),  B = sum [9(K+3M)^2 - 9K - 81M],
   * over such a. Given the signs, if the classes of distinct primes are independent with
   * fibre probability 1/3, then the covariance part of the variance of the number of unordered
   * pairs with both members split is (2/81) A1, and for "both have a root" it is (2/729) B. */
  for (int w0 = 0; w0 < nN;) {
    int w1 = w0 + 1;
    while (w1 < nN && Ns[w1] == Ns[w1 - 1] + 2) w1++;
    int nw = w1 - w0;
    if (nw > 512) { fprintf(stderr, "window too long\n"); return 1; }
    u64 Nlo = Ns[w0], Nhi = Ns[w1 - 1];
    int grp[3][512];
    for (int F = 0; F < 2; F++) for (int j = 0; j < nw && j < 512; j++) {
      int r = (int)(Ns[w0 + j] % FQ[F]);
      grp[F][j] = r == 0 ? 0 : (QRTAB[F][r] ? 1 : 2);
    }
    long long A1[2][3] = {{0}}, BB[2][3] = {{0}};
    #pragma omp parallel
    {
      long long a1[2][3] = {{0}}, bb[2][3] = {{0}};
      #pragma omp for schedule(dynamic, 1 << 16)
      for (u64 i = 2; i <= (Nhi - 5) / 2; i++) {   /* a = 2i + 1 >= 5 */
        unsigned char ta = T[i];
        if (!(ta & 0x80)) continue;
        u64 a = 2 * i + 1;
        for (int F = 0; F < 2; F++) {
          int ca = (ta >> (2 * F)) & 3;
          if (ca != 0 && ca != 2) continue;          /* a must have sign +1 in F */
          long long K[3] = {0}, M[3] = {0};
          for (int j = 0; j < nw; j++) {
            u64 N = Nlo + 2 * (u64)j;
            if (N < a + 5) continue;
            unsigned char tb = T[(N - a) / 2];
            if (!(tb & 0x80)) continue;
            int cb = (tb >> (2 * F)) & 3;
            if (cb == 3) continue;
            if (cb == 1) M[grp[F][j]]++; else K[grp[F][j]]++;
          }
          for (int g = 0; g < 3; g++) {
            a1[F][g] += K[g] * (K[g] - 1);
            bb[F][g] += 9 * (K[g] + 3 * M[g]) * (K[g] + 3 * M[g]) - 9 * K[g] - 81 * M[g];
          }
        }
      }
      #pragma omp critical
      for (int F = 0; F < 2; F++) for (int g = 0; g < 3; g++) { A1[F][g] += a1[F][g]; BB[F][g] += bb[F][g]; }
    }
    for (int F = 0; F < 2; F++) for (int g = 0; g < 3; g++)
      printf("V %llu %d %d %lld %lld\n", (unsigned long long)Nlo, F, g, A1[F][g], BB[F][g]);
    w0 = w1;
  }
  for (int k = 0; k < nN; k++) {
    printf("R %llu %llu\n", (unsigned long long)Ns[k], (unsigned long long)tot[k]);
    for (int F = 0; F < 3; F++) {
      printf("G %llu %d", (unsigned long long)Ns[k], F);
      for (int c1 = 0; c1 < 3; c1++) for (int c2 = 0; c2 < 3; c2++) printf(" %llu", (unsigned long long)cnt[k][F][c1 * 4 + c2]);
      printf("\n");
    }
  }
  return 0;
}
