"""Exhaustive check of lem:Tstar-lock (paper/sections/D-Tstar.tex, App. D).

Builds the Independent Set lock S = S(G0, k, N') of App. D (selection vertices
u, gate g*, counter D = D_{N'} in field form) and computes, by longest-path DP
over all 2^|S| states (C helper ./lpk):
  L_t(S), Lambda(S), and the maximum number of flips of each kind
  (selection, gate, counter) over all starts and all runs;
and Lambda(D) for the counter alone. It compares them with
  (a) L_t(S) <= n0                  if alpha(G0) < k,
  (b) L_t(S) >= 2^(N'+1)            if alpha(G0) >= k,
  (c) Lambda(S) <= 2 n0 + 4 m0 + 2 + 4N' + Lambda(D) <= ... + 10 * 2^N',
  and the per-kind bounds of the proof of (c):
      selection <= n0 + 2 m0, gate <= n0 + 2 m0 + 2, counter <= 4N' + Lambda(D).

Two variants:
  unscaled  as stated in the paper; only instances with 2*3^(N'-1) >= n0
            (eq:Tstar-lam). Also checks lambda_j >= 2*3^(N'-1) >= k.
  scaled    the counter block (couplings inside D, J_{g* j}, h_j and the
            counter part sum_j lambda_j of h_{g*}) multiplied by n0; all
            (N', n0) pairs.
Instances where unscaled S violates eq:Tstar-lam are also run and reported
separately ("not claimed"); they are not counted as violations.

The counter is gen.build(N', 1) from ../hardness/gen.py (Max-Cut weights),
translated to field form by J = -w, h = 0. Before the main loop the script
checks gen.py against an independent re-implementation of the construction
of lem:counter, the weight bound 9^(N'-1), the run of 2^(N'+1)-2 flips from
all -1, and Lambda(D) <= 10 * 2^N'.

Usage:  cc -O2 -o lpk lpk.c && python3 check_lock.py [--quick]
"""
import itertools
import os
import random
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "hardness"))
import gen  # noqa: E402

LPK = os.path.join(HERE, "lpk")
SEL, GATE, CTR = 0, 1, 2


def run_lpk(n, kinds, h, J):
    lines = [str(n), " ".join(map(str, kinds)), " ".join(map(str, h))]
    for i in range(n):
        lines.append(" ".join(str(J.get((min(i, j), max(i, j)), 0)) for j in range(n)))
    out = subprocess.run([LPK], input="\n".join(lines) + "\n", capture_output=True,
                         text=True, check=True).stdout.split()
    lam, lt, m0, m1, m2, _ = map(int, out)
    return lam, lt, (m0, m1, m2)


# ---------------------------------------------------------------- the counter
def counter_from_paper(Np):
    """lem:counter, written from the paper: level i adds p_i, p'_i, s_i, s'_i."""
    tot, edges, lower = [], {}, []
    for _ in range(Np):
        rho = {j: 1 + tot[j] for j in lower}
        R = sum(rho.values())
        p, pp, s, ss = range(len(tot), len(tot) + 4)
        tot += [0, 0, 0, 0]
        for j in lower:
            for (x, w) in ((p, rho[j]), (s, -rho[j])):
                edges[(j, x)] = w
                tot[j] += abs(w); tot[x] += abs(w)
        for (x, y) in ((p, pp), (s, ss)):
            edges[(x, y)] = R + 1
            tot[x] += R + 1; tot[y] += R + 1
        lower += [p, pp, s, ss]
    return len(tot), edges


def counter(Np):
    nD, w = gen.build(Np, 1)
    w = {(min(a, b), max(a, b)): x for (a, b), x in w.items()}
    return nD, w


_counter_cache = {}


def counter_data(Np):
    if Np in _counter_cache:
        return _counter_cache[Np]
    nD, w = counter(Np)
    lam = [1] * nD
    for (a, b), x in w.items():
        lam[a] += abs(x); lam[b] += abs(x)
    J = {e: -x for e, x in w.items()}           # field form J = -w, h = 0
    LamD, LtD, _ = run_lpk(nD, [CTR] * nD, [0] * nD, J)
    _counter_cache[Np] = (nD, w, lam, LamD, LtD)
    return _counter_cache[Np]


def check_counter(Np):
    """Returns a list of problems (empty if gen.py matches lem:counter)."""
    bad = []
    nD, w = counter(Np)
    nP, wP = counter_from_paper(Np)
    wP = {(min(a, b), max(a, b)): x for (a, b), x in wP.items()}
    if nD != 4 * Np or nP != nD or w != wP:
        bad.append("gen.py differs from the construction of lem:counter")
    if max(abs(x) for x in w.values()) > 9 ** (Np - 1):
        bad.append("weight bound 9^(N'-1)")
    _, _, lam, LamD, LtD = counter_data(Np)
    if LtD < 2 ** (Np + 1) - 2:
        bad.append("run from all -1 shorter than 2^(N'+1)-2")
    if LamD > 10 * 2 ** Np:
        bad.append("Lambda(D) > 10*2^N'")
    if min(lam) < 2 * 3 ** (Np - 1):
        bad.append("min lambda_j < 2*3^(N'-1)")
    return bad, LamD, LtD, min(lam)


# ------------------------------------------------------------------- the lock
def build_S(n0, edges, k, Np, scale):
    """Field instance S(G0, k, N'); counter block multiplied by `scale`."""
    nD, w, lam, _, _ = counter_data(Np)
    n = n0 + 1 + nD
    g = n0
    kinds = [SEL] * n0 + [GATE] + [CTR] * nD
    h = [0] * n
    J = {}
    deg = [0] * n0
    for (a, b) in edges:
        J[(a, b)] = -3
        deg[a] += 1; deg[b] += 1
    for u in range(n0):
        h[u] = 3 * (1 - deg[u])
        J[(u, g)] = 1
    for j in range(nD):
        J[(g, g + 1 + j)] = scale * lam[j]
        h[g + 1 + j] = -scale * lam[j]
    for (a, b), x in w.items():
        J[(g + 1 + a, g + 1 + b)] = -scale * x
    h[g] = scale * sum(lam) + n0 - 2 * k + 1
    return n, kinds, h, J


def alpha(n0, edges):
    adj = [0] * n0
    for (a, b) in edges:
        adj[a] |= 1 << b; adj[b] |= 1 << a
    best = 0
    for m in range(1 << n0):
        if all(not (adj[v] & m) for v in range(n0) if (m >> v) & 1):
            best = max(best, bin(m).count("1"))
    return best


def graphs(n0, R, rng):
    """All labelled graphs for n0 <= 3, else R random G(n0, p), p uniform in [0.15, 0.85]."""
    pairs = list(itertools.combinations(range(n0), 2))
    if n0 <= 3:
        for m in range(1 << len(pairs)):
            yield [e for i, e in enumerate(pairs) if (m >> i) & 1]
    else:
        for _ in range(R):
            p = rng.uniform(0.15, 0.85)
            yield [e for e in pairs if rng.random() < p]


CLAIMS = ["(a) L_t<=n0", "(b) L_t>=2^(N'+1)", "(c) Lambda bound",
          "(c) second ineq", "selection<=n0+2m0", "gate<=n0+2m0+2",
          "counter<=4N'+Lambda(D)", "lambda_j>=k"]


class Tally:
    def __init__(self, name):
        self.name, self.count = name, 0
        self.tested = {c: 0 for c in CLAIMS}
        self.viol = {c: 0 for c in CLAIMS}
        self.slack = {c: None for c in CLAIMS}   # (min, max) of bound - value
        self.first = {}

    def record(self, claim, slack, inst):
        self.tested[claim] += 1
        lo, hi = self.slack[claim] or (slack, slack)
        self.slack[claim] = (min(lo, slack), max(hi, slack))
        if slack < 0:
            self.viol[claim] += 1
            self.first.setdefault(claim, inst)

    def report(self):
        print(f"[{self.name}] instances: {self.count}")
        for c in CLAIMS:
            if self.tested[c] == 0:
                continue
            lo, hi = self.slack[c]
            print(f"  {c:24s} tested {self.tested[c]:5d}  violations {self.viol[c]:3d}"
                  f"  slack min {lo:4d} max {hi:5d}")
        for c, inst in self.first.items():
            print(f"  first violation of {c}: {inst}")


def check_instance(tally, n0, edges, k, Np, scale, unscaled):
    n, kinds, h, J = build_S(n0, edges, k, Np, scale)
    Lam, Lt, (msel, mgate, mctr) = run_lpk(n, kinds, h, J)
    _, _, lam, LamD, _ = counter_data(Np)
    m0, a = len(edges), alpha(n0, edges)
    inst = dict(n0=n0, edges=edges, k=k, Np=Np, scale=scale, alpha=a,
                Lt=Lt, Lam=Lam, sel=msel, gate=mgate, ctr=mctr, LamD=LamD)
    tally.count += 1
    if a < k:
        tally.record(CLAIMS[0], n0 - Lt, inst)
    else:
        tally.record(CLAIMS[1], Lt - 2 ** (Np + 1), inst)
    bound = 2 * n0 + 4 * m0 + 2 + 4 * Np + LamD
    tally.record(CLAIMS[2], bound - Lam, inst)
    tally.record(CLAIMS[3], 10 * 2 ** Np - LamD, inst)
    tally.record(CLAIMS[4], n0 + 2 * m0 - msel, inst)
    tally.record(CLAIMS[5], n0 + 2 * m0 + 2 - mgate, inst)
    tally.record(CLAIMS[6], 4 * Np + LamD - mctr, inst)
    if unscaled:
        tally.record(CLAIMS[7], min(lam) - k, inst)


def main():
    quick = "--quick" in sys.argv[1:]
    if not os.path.exists(LPK):
        sys.exit("compile the helper first: cc -O2 -o lpk lpk.c")
    Nps = [1, 2] if quick else [1, 2, 3]
    R_uns, R_sc, R_out = (3, 2, 1) if quick else (25, 15, 5)

    print("counter D_N' (gen.py, field form):")
    ok = True
    for Np in Nps:
        bad, LamD, LtD, lmin = check_counter(Np)
        ok &= not bad
        print(f"  N'={Np}: |D|={4*Np} L_allminus1(D)={LtD} (>= {2**(Np+1)-2})"
              f" Lambda(D)={LamD} (<= {10*2**Np}) min lambda_j={lmin}"
              f" (>= {2*3**(Np-1)})  {'OK' if not bad else bad}")

    uns, sc, out = Tally("unscaled, eq:Tstar-lam holds"), Tally("scaled by n0"), \
        Tally("unscaled, eq:Tstar-lam fails (not claimed)")
    for Np in Nps:
        for n0 in range(1, 8):
            hyp = 2 * 3 ** (Np - 1) >= n0
            rng = random.Random(1000 * Np + n0)
            for edges in graphs(n0, R_uns if hyp else R_out, rng):
                for k in range(1, n0 + 1):
                    check_instance(uns if hyp else out, n0, edges, k, Np, 1, True)
            rng = random.Random(1000 * Np + n0 + 500)
            for edges in graphs(n0, R_sc, rng):
                for k in range(1, n0 + 1):
                    check_instance(sc, n0, edges, k, Np, n0, False)

    print()
    uns.report(); sc.report()
    print(f"total instances checked against lem:Tstar-lock: {uns.count + sc.count}")
    nv = sum(uns.viol.values()) + sum(sc.viol.values())
    print(f"total violations: {nv}{'' if ok else ' (and counter check failed)'}")
    print()
    out.report()


if __name__ == "__main__":
    main()
