/* Longest improving runs of a field instance, with per-kind flip counts.

   Field model: state sigma in {-1,+1}^n, phi_v = h_v + sum_u J_uv sigma(u);
   a flip of v is improving iff sigma(v) * phi_v < 0.
   State encoding: bit v = 1 means sigma(v) = +1; the state t (all -1) is 0.

   Input (stdin):  n
                   kind_0 ... kind_{n-1}      (each in 0..3)
                   h_0 ... h_{n-1}
                   n rows of n integers J_uv  (symmetric, zero diagonal)
   Output (stdout): Lambda L_t M_0 M_1 M_2 M_3
     Lambda = longest run over all starts,
     L_t    = longest run from the all -1 state,
     M_c    = maximum, over all starts and all runs, of the number of
              flips of vertices of kind c.
   Each quantity is a longest path in the improving-flip graph (a DAG, since
   every improving flip strictly increases the energy), computed by memoised
   depth-first search over all 2^n states. A cycle would be reported. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 24
#define NK 4
static int n, L;
static int kind[MAXN];
static long long h[MAXN], J[MAXN][MAXN];
static long long *Tlo[MAXN], *Thi[MAXN];
static short *F[NK + 1];       /* F[0..3]: per-kind maxima, F[4]: total */
static unsigned char *mark;    /* 0 new, 1 on stack, 2 done */

static void solve(unsigned s) {
  mark[s] = 1;
  short best[NK + 1] = {0};
  unsigned lo = s & ((1u << L) - 1), hi = s >> L;
  for (int v = 0; v < n; v++) {
    long long phi = Tlo[v][lo] + Thi[v][hi];
    int sv = (s >> v) & 1 ? 1 : -1;
    if (sv * phi >= 0) continue;
    unsigned t = s ^ (1u << v);
    if (mark[t] == 1) { fprintf(stderr, "cycle found\n"); exit(2); }
    if (mark[t] == 0) solve(t);
    for (int c = 0; c < NK; c++) {
      int val = F[c][t] + (kind[v] == c);
      if (val > best[c]) best[c] = val;
    }
    if (F[NK][t] + 1 > best[NK]) best[NK] = F[NK][t] + 1;
  }
  for (int c = 0; c <= NK; c++) F[c][s] = best[c];
  mark[s] = 2;
}

int main(void) {
  if (scanf("%d", &n) != 1 || n < 1 || n > MAXN) return 1;
  for (int i = 0; i < n; i++) if (scanf("%d", &kind[i]) != 1) return 1;
  for (int i = 0; i < n; i++) if (scanf("%lld", &h[i]) != 1) return 1;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) if (scanf("%lld", &J[i][j]) != 1) return 1;
  L = n / 2;
  int H = n - L;
  for (int v = 0; v < n; v++) {
    Tlo[v] = malloc(sizeof(long long) << L);
    Thi[v] = malloc(sizeof(long long) << H);
    for (unsigned a = 0; a < (1u << L); a++) {
      long long f = h[v];
      for (int u = 0; u < L; u++) f += J[u][v] * (((a >> u) & 1) ? 1 : -1);
      Tlo[v][a] = f;
    }
    for (unsigned b = 0; b < (1u << H); b++) {
      long long f = 0;
      for (int u = 0; u < H; u++) f += J[L + u][v] * (((b >> u) & 1) ? 1 : -1);
      Thi[v][b] = f;
    }
  }
  size_t S = (size_t)1 << n;
  for (int c = 0; c <= NK; c++) F[c] = malloc(sizeof(short) * S);
  mark = calloc(S, 1);
  long best[NK + 1] = {0};
  for (size_t s = 0; s < S; s++) {
    if (!mark[s]) solve((unsigned)s);
    for (int c = 0; c <= NK; c++) if (F[c][s] > best[c]) best[c] = F[c][s];
  }
  printf("%ld %d %ld %ld %ld %ld\n", best[NK], F[NK][0], best[0], best[1],
         best[2], best[3]);
  return 0;
}
