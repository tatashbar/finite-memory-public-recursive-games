"""Exact computations for the paper "Finite Memory in Public Recursive Games".

Everything is computed in rational arithmetic (fractions.Fraction); every test is an
exact comparison and a failed test stops the program with an AssertionError.
Standard library only; no file is read or written; the pseudo-random instances come
from random.Random with fixed seeds, so every run prints the same lines.

Part A  the examples of Section 8 (one-state N/G/F game, its coarsening, the
        three-player L/R game with the shared bit).
Part B  a general evaluator of a finite public controller in a finite recursive game:
        honest terminal law and payoffs (closed live classes get the Never outcome),
        each player's best-response value in the product of state and public
        mode, computed (i) by brute force over deterministic stationary policies and
        (ii) by the linear program of Section 9, solved by an exact simplex method with
        a primal-dual optimality certificate.  Both are compared on random instances.
Part C  the reference profile of the N/G/F game against the finite controllers
        "copy H dates, then N,N" and "copy H dates, then F,F".
Part D  Lemma 5.1 (deterministic attribution) on small random games: the best
        deterministic label map against the worst pure unilateral prefix strategy,
        compared with (N-1) sqrt(mu_0(A)); and the identity mu_i mu_j = mu_0 mu_ij.

The theorems of the paper are proved in the text; this program computes finitely many
instances only.
"""
from fractions import Fraction as Fr
from itertools import product
import random
import sys
import time

CHECKS = [0]


def require(cond, what):
    CHECKS[0] += 1
    if not cond:
        raise AssertionError(what)


def prod(xs):
    r = Fr(1)
    for x in xs:
        r *= x
    return r


NEVER = "Never"

# ---------------------------------------------------------------------------
# Games and controllers
# ---------------------------------------------------------------------------
# A game: n players, live states, actions[s] = tuple of per-player action tuples,
# kernel[(s, a)] = list of outcomes ("L", s2, p) (live successor) or
# ("T", mark, payoff_vector, p) (settlement), never = payoff vector on Never.
# A finite public controller: modes, init, row(m, s, j) -> {action: prob},
# update(m, s, a, s2) -> next mode (deterministic, uses the applied tuple and
# the state transition only).


class Game:
    def __init__(self, n, states, actions, kernel, never, marks):
        self.n, self.states, self.actions = n, states, actions
        self.kernel, self.never, self.marks = kernel, tuple(never), tuple(marks)
        for s in states:
            for a in product(*actions[s]):
                require(sum(o[-1] for o in kernel[(s, a)]) == 1, "kernel row sums to 1")
                require(all(o[-1] >= 0 for o in kernel[(s, a)]), "kernel nonnegative")


class Controller:
    def __init__(self, modes, init, row, update):
        self.modes, self.init, self.row, self.update = modes, init, row, update


def _add(outs, key, p):
    if p:
        outs[key] = outs.get(key, Fr(0)) + p


def honest_chain(game, ctl):
    """Markov chain on (state, mode) when every player follows the controller."""
    ch = {}
    for s in game.states:
        for m in ctl.modes:
            outs = {}
            for a in product(*game.actions[s]):
                pa = prod(Fr(ctl.row(m, s, j).get(a[j], 0)) for j in range(game.n))
                if not pa:
                    continue
                for o in game.kernel[(s, a)]:
                    if o[0] == "L":
                        _add(outs, ("L", (o[1], ctl.update(m, s, a, o[1]))), pa * o[-1])
                    else:
                        _add(outs, ("T", o[1], tuple(o[2])), pa * o[-1])
            ch[(s, m)] = list(outs.items())
    return ch


def tester_mdp(game, ctl, i):
    """Product MDP of player i against the controller rows of the other players."""
    mdp = {}
    for s in game.states:
        for m in ctl.modes:
            mdp[(s, m)] = {}
            for ai in game.actions[s][i]:
                outs = {}
                for a in product(*game.actions[s]):
                    if a[i] != ai:
                        continue
                    pa = prod(Fr(ctl.row(m, s, j).get(a[j], 0)) for j in range(game.n) if j != i)
                    if not pa:
                        continue
                    for o in game.kernel[(s, a)]:
                        if o[0] == "L":
                            _add(outs, ("L", (o[1], ctl.update(m, s, a, o[1]))), pa * o[-1])
                        else:
                            _add(outs, ("T", o[1], tuple(o[2])), pa * o[-1])
                mdp[(s, m)][ai] = list(outs.items())
    return mdp


# ---------------------------------------------------------------------------
# Exact linear algebra
# ---------------------------------------------------------------------------

def solve(Mat, rhs):
    """Gauss-Jordan elimination over the rationals; rhs is a list of row vectors."""
    n = len(Mat)
    A = [list(Mat[r]) + list(rhs[r]) for r in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        require(piv is not None, "nonsingular system")
        A[c], A[piv] = A[piv], A[c]
        inv = 1 / A[c][c]
        A[c] = [x * inv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]


# ---------------------------------------------------------------------------
# Absorbing-chain evaluation with closed live classes given the Never outcome
# ---------------------------------------------------------------------------

def evaluate_chain(ch, n, marks, never):
    """Return {x: (law over marks and Never, payoff vector)} for a finite chain.
    Recurrent live states are found from strongly connected components: a state is
    recurrent iff its component is closed (no settlement and no exit)."""
    X = list(ch)
    succ = {x: [k[1] for k, p in ch[x] if k[0] == "L"] for x in X}
    reach = {}
    for x in X:
        seen, stack = {x}, [x]
        while stack:
            y = stack.pop()
            for z in succ[y]:
                if z not in seen:
                    seen.add(z)
                    stack.append(z)
        reach[x] = seen
    recurrent = set()
    for x in X:
        comp = {y for y in reach[x] if x in reach[y]}
        if comp == reach[x] and all(k[0] == "L" for y in comp for k, p in ch[y]):
            recurrent.add(x)
    labels = list(marks) + [NEVER]
    width = len(labels) + n
    never_vec = [Fr(int(l == NEVER)) for l in labels] + [Fr(v) for v in never]
    trans = [x for x in X if x not in recurrent]
    pos = {x: k for k, x in enumerate(trans)}
    Mat, rhs = [], []
    for x in trans:
        row = [Fr(0)] * len(trans)
        row[pos[x]] += 1
        b = [Fr(0)] * width
        for k, p in ch[x]:
            if k[0] == "L":
                if k[1] in recurrent:
                    b = [u + p * v for u, v in zip(b, never_vec)]
                else:
                    row[pos[k[1]]] -= p
            else:
                b[labels.index(k[1])] += p
                for j in range(n):
                    b[len(labels) + j] += p * Fr(k[2][j])
        Mat.append(row)
        rhs.append(b)
    sol = solve(Mat, rhs) if trans else []
    out = {}
    for x in X:
        vec = never_vec if x in recurrent else sol[pos[x]]
        law = dict(zip(labels, vec[:len(labels)]))
        require(sum(law.values()) == 1, "terminal law sums to 1")
        out[x] = (law, tuple(vec[len(labels):]))
    return out


# ---------------------------------------------------------------------------
# Best-response values: brute force and the linear program of Section 9
# ---------------------------------------------------------------------------

def br_brute(mdp, i, n, marks, never):
    """Pointwise maximum over deterministic stationary policies; asserts that one
    policy attains the maximum at every state simultaneously."""
    X = list(mdp)
    results = []
    for choice in product(*(list(mdp[x]) for x in X)):
        ev = evaluate_chain({x: mdp[x][c] for x, c in zip(X, choice)}, n, marks, never)
        results.append((choice, ev))
    V = {x: max(ev[x][1][i] for _, ev in results) for x in X}
    att = [(c, ev) for c, ev in results if all(ev[x][1][i] == V[x] for x in X)]
    require(att, "one stationary policy attains the best value everywhere")
    return V, att, len(results)


def sure_never_set(mdp):
    """Greatest set W of states with an action whose outcomes are all live and in W."""
    W = set(mdp)
    while True:
        W2 = {x for x in W
              if any(all(k[0] == "L" and k[1] in W for k, p in outs) for outs in mdp[x].values())}
        if W2 == W:
            return W
        W = W2


def simplex_max(E, d, obj):
    """max obj.y subject to E y = d, y >= 0 (d >= 0), exact two-phase tableau simplex
    with Bland's rule.  Returns ("optimal", y, basis), ("infeasible",) or ("unbounded",)."""
    m, nv = len(E), len(E[0])
    T = [[Fr(v) for v in E[r]] + [Fr(int(c == r)) for c in range(m)] + [Fr(d[r])] for r in range(m)]
    basis = [nv + r for r in range(m)]

    def pivot(r, c):
        inv = 1 / T[r][c]
        T[r] = [x * inv for x in T[r]]
        for k in range(len(T)):
            if k != r and T[k][c] != 0:
                f = T[k][c]
                T[k] = [x - f * y for x, y in zip(T[k], T[r])]
        basis[r] = c

    def run(cost, allowed):
        while True:
            enter = None
            for c in allowed:
                if c in basis:
                    continue
                rc = cost[c] - sum(cost[basis[r]] * T[r][c] for r in range(len(T)))
                if rc > 0:
                    enter = c
                    break
            if enter is None:
                return "optimal"
            best = None
            for r in range(len(T)):
                if T[r][enter] > 0:
                    ratio = T[r][-1] / T[r][enter]
                    if best is None or ratio < best[0] or (ratio == best[0] and basis[r] < basis[best[1]]):
                        best = (ratio, r)
            if best is None:
                return "unbounded"
            pivot(best[1], enter)

    cost1 = [Fr(0)] * nv + [Fr(-1)] * m
    run(cost1, list(range(nv + m)))
    if sum(T[r][-1] for r in range(len(T)) if basis[r] >= nv) > 0:
        return ("infeasible",)
    r = 0
    while r < len(T):
        if basis[r] >= nv:
            c = next((c for c in range(nv) if T[r][c] != 0), None)
            if c is None:
                del T[r]
                del basis[r]
                continue
            pivot(r, c)
        r += 1
    cost2 = [Fr(v) for v in obj] + [Fr(0)] * m
    if run(cost2, list(range(nv))) == "unbounded":
        return ("unbounded",)
    y = [Fr(0)] * nv
    for r, c in enumerate(basis):
        y[c] = T[r][-1]
    return ("optimal", y, list(basis))


def br_lp(mdp, i, never, use_sure_never=True):
    """Section 9: after subtracting the Never payoff, minimize sum_x v(x) subject to
    v(x) >= r(x,a) + sum P(x'|x,a) v(x') for every action and v(x) >= 0 on the
    greatest sure-Never set.  Solved through its dual by the exact simplex method; the
    primal optimum is recovered from the optimal basis and certified exactly.
    Returns {x: value} or the string "unbounded" (when the LP has no finite optimum)."""
    X = list(mdp)
    pos = {x: k for k, x in enumerate(X)}
    nX = len(X)
    rows, rhs = [], []
    for x in X:
        for act, outs in mdp[x].items():
            row = [Fr(0)] * nX
            row[pos[x]] += 1
            r = Fr(0)
            for k, p in outs:
                if k[0] == "L":
                    row[pos[k[1]]] -= p
                else:
                    r += p * (Fr(k[2][i]) - Fr(never[i]))
            rows.append(row)
            rhs.append(r)
    if use_sure_never:
        for x in sure_never_set(mdp):
            row = [Fr(0)] * nX
            row[pos[x]] = Fr(1)
            rows.append(row)
            rhs.append(Fr(0))
    E = [[rows[k][s] for k in range(len(rows))] for s in range(nX)]
    res = simplex_max(E, [Fr(1)] * nX, rhs)
    if res[0] == "infeasible":
        return "unbounded"  # dual infeasible and primal feasible: primal unbounded below
    require(res[0] == "optimal", "dual bounded since primal feasible")
    _, y, basis = res
    require(len(basis) == nX, "full-rank basis")
    sol = solve([rows[k] for k in basis], [[rhs[k]] for k in basis])
    v = [s[0] for s in sol]
    # exact optimality certificate
    require(all(sum(a * b for a, b in zip(rows[k], v)) >= rhs[k] for k in range(len(rows))), "primal feasible")
    require(all(t >= 0 for t in y), "dual nonnegative")
    require(all(sum(rows[k][s] * y[k] for k in range(len(rows))) == 1 for s in range(nX)), "dual feasible")
    require(sum(r * t for r, t in zip(rhs, y)) == sum(v), "zero duality gap")
    return {x: v[pos[x]] + Fr(never[i]) for x in X}


def tv(p, q):
    keys = set(p) | set(q)
    return sum(abs(p.get(k, 0) - q.get(k, 0)) for k in keys) / 2


# ---------------------------------------------------------------------------
# Part A: examples of Section 8
# ---------------------------------------------------------------------------
N_, G_, F_ = "N", "G", "F"


def ngf_game():
    acts = (N_, G_, F_)
    kernel = {}
    for a in product(acts, repeat=2):
        if F_ in a:
            kernel[("x", a)] = [("T", "Force", (-1, -1), Fr(1))]
        elif a == (G_, G_):
            kernel[("x", a)] = [("T", "Gate", (-1, -1), Fr(1))]
        else:
            kernel[("x", a)] = [("L", "x", Fr(1))]
    return Game(2, ["x"], {"x": (acts, acts)}, kernel, (0, 0), ("Gate", "Force"))


FAIR = {N_: Fr(1, 2), G_: Fr(1, 2)}


def ngf_controller(H, suffix):
    """Copy the reference (fair N/G) for H dates, then play the suffix forever.
    suffix None means the reference itself (one mode)."""
    if suffix is None:
        return Controller([0], 0, lambda m, s, j: FAIR, lambda m, s, a, s2: 0)
    last = {"NN": {N_: Fr(1)}, "FF": {F_: Fr(1)}}[suffix]
    return Controller(list(range(H + 1)), 0,
                      lambda m, s, j: FAIR if m < H else last,
                      lambda m, s, a, s2: min(m + 1, H))


def lr_game():
    """Three players at L choose labels 0/1; if both opponents (players 1, 2) match the
    tester's (player 0) label, settle with (-1,0,0); else L or R with 1/2 each.
    At R every tuple renews.  Never pays 0."""
    acts = (0, 1)
    kernel = {}
    for a in product(acts, repeat=3):
        if a[1] == a[0] and a[2] == a[0]:
            kernel[("L", a)] = [("T", "Settle", (-1, 0, 0), Fr(1))]
        else:
            kernel[("L", a)] = [("L", "L", Fr(1, 2)), ("L", "R", Fr(1, 2))]
        kernel[("R", a)] = [("L", "R", Fr(1))]
    return Game(3, ["L", "R"], {"L": (acts,) * 3, "R": (acts,) * 3}, kernel, (0, 0, 0), ("Settle",))


def lr_controller(p, q, tester_row=None):
    rows = {0: tester_row or {0: Fr(1, 2), 1: Fr(1, 2)},
            1: {1: p, 0: 1 - p}, 2: {1: q, 0: 1 - q}}
    return Controller([0], 0, lambda m, s, j: rows[j], lambda m, s, a, s2: 0)


def part_a():
    print("Part A. Examples of Section 8")
    g = ngf_game()
    ref = ngf_controller(0, None)
    ev = evaluate_chain(honest_chain(g, ref), 2, g.marks, g.never)[("x", 0)]
    require(ev[0] == {"Gate": 1, "Force": 0, NEVER: 0} and ev[1] == (-1, -1), "reference law")
    for H in range(1, 7):
        nn = ngf_controller(H, "NN")
        evn = evaluate_chain(honest_chain(g, nn), 2, g.marks, g.never)[("x", 0)]
        require(evn[0][NEVER] == Fr(3, 4) ** H, "honest survival through H is (3/4)^H")
    print("  N/G/F game: reference fair N/G: honest law Gate 1, payoffs (-1,-1);"
          " honest survival through H dates = (3/4)^H for H = 1..6 (from the Never mass of the N,N suffix)")
    for i in (0, 1):
        mdp = tester_mdp(g, ref, i)
        V, att, npol = br_brute(mdp, i, 2, g.marks, g.never)
        Vlp = br_lp(mdp, i, g.never)
        require(V[("x", 0)] == 0 == Vlp[("x", 0)], "best response worth zero")
        require(any(c == (N_,) and ev2[("x", 0)][0][NEVER] == 1 for c, ev2 in att), "always N attains it by never settling")
        require(br_lp(mdp, i, g.never, use_sure_never=False)[("x", 0)] == -1,
                "without the sure-Never rows the LP gives -1, not the value 0")
    # individual minimizing value: opponent plays F at once
    force_now = Controller([0], 0, lambda m, s, j: {F_: Fr(1)}, lambda m, s, a, s2: 0)
    for i in (0, 1):
        mdp = tester_mdp(g, force_now, i)
        require(br_brute(mdp, i, 2, g.marks, g.never)[0][("x", 0)] == -1 == br_lp(mdp, i, g.never)[("x", 0)],
                "minimizing value -1")
    print("  best-response value of each player against the reference = 0 (attained by always N, Never mass 1);"
          " brute force and LP agree; the LP without the sure-Never rows would give -1")
    print("  opponent playing F at once caps each player at -1 = lowest payoff of the game, so the minimizing value is -1")
    # coarsening: the applied labels on renewals are erased
    for H in range(1, 7):
        honest = Fr(3, 4) ** H
        # deviation 'always N' by player i against the fair opponent: every date renews
        mdp_mass = []
        for i in (0, 1):
            alwaysN = Controller(list(range(H + 1)), 0,
                                 lambda m, s, j, i=i: ({N_: Fr(1)} if j == i else FAIR) if m < H else {N_: Fr(1)},
                                 lambda m, s, a, s2: min(m + 1, H))
            mdp_mass.append(evaluate_chain(honest_chain(g, alwaysN), 2, g.marks, g.never)[("x", 0)][0][NEVER])
        require(mdp_mass == [1, 1], "both always-N deviations put mass 1 on the coarsened word")
        # a randomized classifier tagging player 0 with probability r errs with r or 1-r
        grid = [Fr(k, 64) for k in range(65)]
        require(min(max(r, 1 - r) for r in grid) == Fr(1, 2), "error at least 1/2")
        require(honest == Fr(3, 4) ** H, "honest mass of the word")
    print("  coarsened data: both always-N deviations put mass 1 on the single live word (honest mass (3/4)^H);"
          " a classifier tagging player 1 with probability r has errors r and 1-r, max >= 1/2 (equality at r = 1/2)")

    # three-player L/R example
    lg = lr_game()
    fair = lr_controller(Fr(1, 2), Fr(1, 2))
    for trow in ({0: Fr(1)}, {1: Fr(1)}, {0: Fr(1, 2), 1: Fr(1, 2)}, {0: Fr(1, 3), 1: Fr(2, 3)}):
        ev = evaluate_chain(honest_chain(lg, lr_controller(Fr(1, 2), Fr(1, 2), trow)), 3, lg.marks, lg.never)
        require(ev[("L", 0)][0] == {"Settle": Fr(2, 5), NEVER: Fr(3, 5)}, "2/5 settlement against every tester row")
        require(ev[("R", 0)][0] == {"Settle": 0, NEVER: 1}, "f(R) = 0")
    mdp = tester_mdp(lg, fair, 0)
    V, att, _ = br_brute(mdp, 0, 3, lg.marks, lg.never)
    Vlp = br_lp(mdp, 0, lg.never)
    require(V[("L", 0)] == Vlp[("L", 0)] == Fr(-2, 5) and V[("R", 0)] == 0, "tester cap -2/5")
    renew = sum(p for k, p in mdp[("L", 0)][0] if k == ("L", ("L", 0)))
    require(renew == Fr(3, 8), "renewal probability 3/8")
    require(Fr(1, 4) / (1 - Fr(3, 8)) == Fr(2, 5), "geometric sum")
    print("  L/R game, fair independent opponents: settlement 2/5 and Never 3/5 from L against the tester rows"
          " 0, 1, 1/2, 1/3; f(R) = 0; L-renewal probability 3/8; (1/4)/(1-3/8) = 2/5; tester best response -2/5"
          " (brute force and LP)")
    # stationary independent opponents on a grid: tester value -2z/(1+z), z = min match probability
    worst = None
    for a in range(13):
        for b in range(13):
            p, q = Fr(a, 12), Fr(b, 12)
            z = min(p * q, (1 - p) * (1 - q))
            require(z <= Fr(1, 4), "z <= 1/4")
            require(z + (1 - z) * Fr(2, 5) / 2 <= Fr(2, 5), "f(L) = 2/5 is a supersolution")
            mdp = tester_mdp(lg, lr_controller(p, q), 0)
            v = br_lp(mdp, 0, lg.never)[("L", 0)]
            require(v == -2 * z / (1 + z), "value -2z/(1+z)")
            require(v == br_brute(mdp, 0, 3, lg.marks, lg.never)[0][("L", 0)], "LP = brute force")
            worst = v if worst is None else min(worst, v)
    require(worst == Fr(-2, 5), "minimum over the grid is -2/5")
    # one step of the operator T of Lemma 4.1 at v(L) = -2/5, v(R) = 0:
    # max_a [-m_a + (1-m_a)(v(L)+v(R))/2] = -1/5 - (4/5) min_a m_a; min over product rows
    vals = []
    for a in range(13):
        for b in range(13):
            p, q = Fr(a, 12), Fr(b, 12)
            m = [(1 - p) * (1 - q), p * q]
            vals.append(max(-x + (1 - x) * Fr(-2, 5) / 2 for x in m))
    require(min(vals) == Fr(-2, 5), "T v(L) = v(L) on the grid")
    print("  stationary independent opponents (p, q) on the grid of twelfths: tester value = -2z/(1+z) with"
          " z = min(pq,(1-p)(1-q)) <= 1/4; minimum -2/5 at p = q = 1/2; LP = brute force at all 169 points;"
          " the operator of Lemma 4.1 maps v(L) = -2/5 to -2/5 (grid)")
    # shared fair bit (correlated opponents, not a product)
    shared = {("L", 0): {}, ("R", 0): {0: [(("L", ("R", 0)), Fr(1))]}}
    for t in (0, 1):
        shared[("L", 0)][t] = [(("T", "Settle", (-1, 0, 0)), Fr(1, 2)),
                               (("L", ("L", 0)), Fr(1, 4)), (("L", ("R", 0)), Fr(1, 4))]
    V, att, _ = br_brute(shared, 0, 3, lg.marks, lg.never)
    require(V[("L", 0)] == Fr(-2, 3) == br_lp(shared, 0, lg.never)[("L", 0)], "shared bit gives -2/3")
    require(att[0][1][("L", 0)][0] == {"Settle": Fr(2, 3), NEVER: Fr(1, 3)}, "shared bit law")
    print("  shared fair bit for the two opponents: match probability 1/2 for either tester label;"
          " tester value -2/3 (settlement 2/3, Never 1/3)")


# ---------------------------------------------------------------------------
# Part B: random instances, brute force against the LP
# ---------------------------------------------------------------------------

def rand_frac_row(rng, keys, allow_zero=True):
    while True:
        w = [rng.choice([0, 1, 2, 3]) if allow_zero else rng.choice([1, 2, 3]) for _ in keys]
        if sum(w):
            return {k: Fr(x, sum(w)) for k, x in zip(keys, w) if x}


def random_instance(rng, n, nstates, nacts, nmodes, never_kind):
    states = list(range(nstates))
    acts = tuple(range(nacts))
    marks = ("a", "b")
    kernel = {}
    for s in states:
        for a in product(acts, repeat=n):
            w = [rng.choice([0, 0, 1, 2]) for _ in range(2 + nstates)]
            if not sum(w):
                w[2 + rng.randrange(nstates)] = 1
            tot = sum(w)
            outs = []
            for k, mk in enumerate(marks):
                if w[k]:
                    outs.append(("T", mk, tuple(rng.randint(-3, 3) for _ in range(n)), Fr(w[k], tot)))
            for s2 in states:
                if w[2 + s2]:
                    outs.append(("L", s2, Fr(w[2 + s2], tot)))
            kernel[(s, a)] = outs
    if never_kind == "high":
        never = (4,) * n
    elif never_kind == "low":
        never = (-4,) * n
    else:
        never = tuple(rng.randint(-3, 3) for _ in range(n))
    g = Game(n, states, {s: (acts,) * n for s in states}, kernel, never, marks)
    modes = list(range(nmodes))
    rows = {(m, s, j): rand_frac_row(rng, acts) for m in modes for s in states for j in range(n)}
    upd = {(m, s, a, s2): rng.randrange(nmodes) for m in modes for s in states
           for a in product(acts, repeat=n) for s2 in states}
    ctl = Controller(modes, 0, lambda m, s, j: rows[(m, s, j)], lambda m, s, a, s2: upd[(m, s, a, s2)])
    return g, ctl


def part_b():
    print("Part B. Finite public controllers on random recursive games: brute force against the LP of Section 9")
    rng = random.Random(20261211)
    stats = {"instances": 0, "testers": 0, "states": 0, "policies": 0,
             "never_best": 0, "never_worst_settles": 0, "nosure_differs": 0, "honest_lp": 0}
    for n, nst, nac, nmo, count in ((2, 2, 2, 2, 40), (2, 2, 3, 2, 30), (3, 2, 2, 2, 30), (2, 3, 2, 2, 20)):
        for kind in ("high", "low", "mid"):
            for _ in range(count):
                g, ctl = random_instance(rng, n, nst, nac, nmo, kind)
                stats["instances"] += 1
                hon = evaluate_chain(honest_chain(g, ctl), n, g.marks, g.never)
                # honest payoffs by the LP with a single action per state
                hch = honest_chain(g, ctl)
                one = {x: {0: hch[x]} for x in hch}
                for i in range(n):
                    vi = br_lp(one, i, g.never)
                    require(all(vi[x] == hon[x][1][i] for x in hch), "honest payoff: chain = LP")
                    stats["honest_lp"] += 1
                x0 = (g.states[0], ctl.init)
                for i in range(n):
                    mdp = tester_mdp(g, ctl, i)
                    V, att, npol = br_brute(mdp, i, n, g.marks, g.never)
                    Vlp = br_lp(mdp, i, g.never)
                    require(Vlp == V, "brute force = LP at every product state")
                    require(V[x0] >= hon[x0][1][i], "best response at least honest payoff")
                    stats["testers"] += 1
                    stats["states"] += len(V)
                    stats["policies"] += npol
                    nev = att[0][1][x0][0][NEVER]
                    if kind == "high" and nev > 0:
                        stats["never_best"] += 1
                    if kind == "low" and x0 in sure_never_set(mdp) and nev < 1:
                        stats["never_worst_settles"] += 1
                    alt = br_lp(mdp, i, g.never, use_sure_never=False)
                    if alt != V:
                        stats["nosure_differs"] += 1
    print(f"  {stats['instances']} random games with a random 2-mode public controller (2 or 3 players, 2 or 3 states,"
          f" 2 or 3 actions; Never payoff above, below or among the terminal payoffs)")
    print(f"  {stats['testers']} tester MDPs, {stats['states']} product states, {stats['policies']} deterministic"
          f" stationary policies evaluated: brute-force value = exact LP value at every product state,"
          f" each LP with an exact primal-dual certificate")
    print(f"  honest payoffs: absorbing-chain value = one-action LP value in {stats['honest_lp']} cases")
    print(f"  cases with Never above all payoffs whose best response keeps positive Never mass: {stats['never_best']}")
    print(f"  cases with Never below all payoffs where the tester could stay live forever but the best response"
          f" settles with positive probability: {stats['never_worst_settles']}")
    print(f"  cases where dropping the sure-Never rows changes the LP answer: {stats['nosure_differs']}")
    require(stats["never_best"] > 0 and stats["never_worst_settles"] > 0 and stats["nosure_differs"] > 0,
            "the random families contain each kind of case")
    # explicit case where never settling is the worst outcome
    g = ngf_game()
    g_low = Game(2, g.states, g.actions, g.kernel, (-2, -2), g.marks)
    ref = ngf_controller(0, None)
    nn = ngf_controller(2, "NN")
    for ctl, want in ((ref, -1), (nn, -1)):
        mdp = tester_mdp(g_low, ctl, 0)
        V, att, _ = br_brute(mdp, 0, 2, g_low.marks, g_low.never)
        require(V[("x", 0)] == want == br_lp(mdp, 0, g_low.never)[("x", 0)], "Never worst: settle")
        require(att[0][1][("x", 0)][0][NEVER] == 0, "best response settles surely")
    print("  N/G/F game with Never payoff -2 (never settling is the worst outcome): best response -1 against the"
          " reference and against 'copy 2 dates then N,N' (the tester settles by F), brute force = LP")
    # Section 9: positive support must not be pruned
    for p in (Fr(1, 2), Fr(1, 17), Fr(1, 1009), Fr(1, 10 ** 9), Fr(0)):
        ch = {"s": [(("T", "yes", (1,)), p), (("L", "s"), 1 - p)] if p else [(("L", "s"), Fr(1))]}
        law = evaluate_chain(ch, 1, ("yes",), (0,))["s"][0]
        require(law == ({"yes": 1, NEVER: 0} if p else {"yes": 0, NEVER: 1}), "support face")
    print("  self-loop with terminal chance p: settlement 1 for p = 1/2, 1/17, 1/1009, 10^-9 and 0 for p = 0")


# ---------------------------------------------------------------------------
# Part C: the theorem illustrated on the N/G/F game
# ---------------------------------------------------------------------------

def part_c():
    print("Part C. Reference fair N/G against 'copy H dates then N,N' and 'copy H dates then F,F'")
    g = ngf_game()
    ref = ngf_controller(0, None)
    hr = evaluate_chain(honest_chain(g, ref), 2, g.marks, g.never)[("x", 0)]
    br_ref = [br_lp(tester_mdp(g, ref, i), i, g.never)[("x", 0)] for i in (0, 1)]
    print("  H | suffix | TV(mark law) | payoff error | BR values (brute, LP) | max BR error")
    for H in (1, 2, 3, 4, 5, 6, 10, 20):
        for suffix in ("NN", "FF"):
            ctl = ngf_controller(H, suffix)
            ev = evaluate_chain(honest_chain(g, ctl), 2, g.marks, g.never)[("x", 0)]
            d_law = tv(ev[0], hr[0])
            d_pay = max(abs(a - b) for a, b in zip(ev[1], hr[1]))
            brl, brb = [], []
            for i in (0, 1):
                mdp = tester_mdp(g, ctl, i)
                brl.append(br_lp(mdp, i, g.never)[("x", 0)])
                if H <= 6:
                    brb.append(br_brute(mdp, i, 2, g.marks, g.never)[0][("x", 0)])
            if brb:
                require(brb == brl, "brute force = LP")
            p = Fr(3, 4) ** H
            require(d_law == p, "TV = (3/4)^H")
            if suffix == "NN":
                require(d_pay == p and brl == [0, 0], "N,N suffix keeps the best responses")
            else:
                require(d_pay == 0 and brl == [-1, -1], "F,F suffix loses the whole best-response payoff")
            dbr = max(abs(a - b) for a, b in zip(brl, br_ref))
            print(f"  {H} | {suffix} | {d_law} | {d_pay} | {tuple(str(v) for v in brl)}"
                  f"{' (both methods)' if brb else ' (LP only)'} | {dbr}")
    print("  reference: honest law Gate 1, payoffs (-1,-1), best responses (0, 0)")


# ---------------------------------------------------------------------------
# Part D: Lemma 5.1 on small games
# ---------------------------------------------------------------------------

class PrefixGame:
    """Length-H prefix tree of a game with full observation of applied tuples."""

    def __init__(self, n, acts, nstates, kernel, ref, H, start=0):
        # kernel[(s, a)] = list over 1 + nstates: [settle prob, live prob to 0, ...]
        self.n, self.acts, self.H, self.kernel, self.ref = n, acts, H, kernel, ref
        self.tuples = list(product(acts, repeat=n))
        self.levels = [[((), start)]]
        for _ in range(H):
            nxt = []
            for h, s in self.levels[-1]:
                for a in self.tuples:
                    for s2 in range(nstates):
                        if kernel[(s, a)][1 + s2] > 0:
                            nxt.append((h + ((a, s2),), s2))
            self.levels.append(nxt)
        self.state = {h: s for lev in self.levels for h, s in lev}
        self.leaves = [h for h, s in self.levels[H]]
        self.internal = [h for k in range(H) for h, s in self.levels[k]]

    def law(self, strat):
        """strat[j] is None (reference) or a dict history -> pure action."""
        mu = {(): Fr(1)}
        for k in range(self.H):
            new = {}
            for h, s in self.levels[k]:
                w = mu[h]
                for a in self.tuples:
                    pa = w
                    for j in range(self.n):
                        pa *= (Fr(int(a[j] == strat[j][h])) if strat[j] is not None else self.ref(h, j)[a[j]])
                    if not pa:
                        for s2 in range(len(self.kernel[(s, a)]) - 1):
                            if self.kernel[(s, a)][1 + s2] > 0:
                                new[h + ((a, s2),)] = Fr(0)
                        continue
                    for s2 in range(len(self.kernel[(s, a)]) - 1):
                        q = self.kernel[(s, a)][1 + s2]
                        if q > 0:
                            new[h + ((a, s2),)] = pa * q
            mu = new
        return mu

    def worst(self, i, bad):
        """max over pure adaptive prefix strategies of player i of P_i(leaf in bad)."""
        val = {h: Fr(int(h in bad)) for h in self.leaves}
        for k in reversed(range(self.H)):
            for h, s in self.levels[k]:
                best = Fr(0)
                for ai in self.acts:
                    tot = Fr(0)
                    for a in self.tuples:
                        if a[i] != ai:
                            continue
                        pa = prod(self.ref(h, j)[a[j]] for j in range(self.n) if j != i)
                        if not pa:
                            continue
                        for s2 in range(len(self.kernel[(s, a)]) - 1):
                            q = self.kernel[(s, a)][1 + s2]
                            if q > 0:
                                tot += pa * q * val[h + ((a, s2),)]
                    best = max(best, tot)
                val[h] = best
        return val[()]

    def best_label_map(self, A):
        memo = {}

        def w(i, bad):
            key = (i, bad)
            if key not in memo:
                memo[key] = self.worst(i, set(bad))
            return memo[key]
        best = None
        for c in product(range(self.n), repeat=len(A)):
            cost = max(w(i, frozenset(h for h, l in zip(A, c) if l != i)) for i in range(self.n))
            if best is None or cost < best:
                best = cost
        return best


def random_prefix_game(rng, n, H, nstates=2):
    acts = (0, 1)
    kernel = {}
    for s in range(nstates):
        for a in product(acts, repeat=n):
            w = [rng.choice([0, 1, 2, 3]) for _ in range(1 + nstates)]
            if not sum(w[1:]):
                w[1 + rng.randrange(nstates)] = 1
            kernel[(s, a)] = [Fr(x, sum(w)) for x in w]
    table = {}

    def ref(h, j):
        if (h, j) not in table:
            c = rng.randint(0, 6)
            table[(h, j)] = {1: Fr(c, 6), 0: 1 - Fr(c, 6)}
        return table[(h, j)]
    pg = PrefixGame(n, acts, nstates, kernel, ref, H)
    for h in pg.internal:  # fix the table now, in a fixed order
        for j in range(n):
            ref(h, j)
    return pg


def check_attribution(pg, A, tag, stats):
    mu0 = pg.law([None] * pg.n)
    mass = sum(mu0[h] for h in A)
    opt = pg.best_label_map(A)
    bound_sq = (pg.n - 1) ** 2 * mass
    require(opt * opt <= bound_sq, "Lemma 5.1 bound")
    if mass == 0:
        require(opt == 0, "zero honest mass: exact attribution")
        stats["zero"] += 1
    else:
        r = opt * opt / bound_sq
        if r > stats["ratio"][0]:
            stats["ratio"] = (r, tag, opt, mass, len(A))
    stats["sets"] += 1


def part_d():
    print("Part D. Lemma 5.1: best deterministic label map against the worst pure unilateral prefix strategy")
    # N/G/F all-N word, labels observed
    acts = (N_, G_, F_)
    kernel = {}
    for a in product(acts, repeat=2):
        kernel[(0, a)] = [Fr(1), Fr(0)] if (F_ in a or a == (G_, G_)) else [Fr(0), Fr(1)]
    ref = lambda h, j: {N_: Fr(1, 2), G_: Fr(1, 2), F_: Fr(0)}
    for H in (1, 2, 3, 4):
        pg = PrefixGame(2, acts, 1, kernel, ref, H)
        word = (((N_, N_), 0),) * H
        mu0 = pg.law([None, None])
        opt = pg.best_label_map([word])
        require(mu0[word] == Fr(1, 4) ** H and opt == Fr(1, 2) ** H and opt * opt == mu0[word],
                "all-N word: bound attained")
    print("  N/G/F game, A = {all-N word of length H}, H = 1..4: mu_0(A) = (1/4)^H, best label error = (1/2)^H"
          " = (N-1) sqrt(mu_0(A)): the bound of Lemma 5.1 holds with equality")
    # DP against enumeration of pure strategies (one instance)
    rng = random.Random(7)
    pg = random_prefix_game(rng, 2, 2)
    A = rng.sample(pg.leaves, 5)
    bad = set(A[:3])
    best = Fr(0)
    for x in product(pg.acts, repeat=len(pg.internal)):
        st = dict(zip(pg.internal, x))
        mu = pg.law([st, None])
        best = max(best, sum(mu[h] for h in bad))
    require(best == pg.worst(0, bad), "dynamic program = enumeration of pure strategies")
    print(f"  check of the dynamic program: enumeration of all {len(pg.acts) ** len(pg.internal)} pure prefix"
          f" strategies gives the same worst misattribution")
    # identity mu_i mu_j = mu_0 mu_ij with history-dependent reference rows
    idn = 0
    for n, H in ((2, 2), (3, 2)):
        for _ in range(5):
            pg = random_prefix_game(rng, n, H)
            mu0 = pg.law([None] * n)
            for _ in range(20):
                i, j = rng.sample(range(n), 2)
                si = {h: rng.choice(pg.acts) for h in pg.internal}
                sj = {h: rng.choice(pg.acts) for h in pg.internal}
                st_i = [None] * n
                st_i[i] = si
                st_j = [None] * n
                st_j[j] = sj
                st_ij = [None] * n
                st_ij[i], st_ij[j] = si, sj
                mi, mj, mij = pg.law(st_i), pg.law(st_j), pg.law(st_ij)
                for h in pg.leaves:
                    require(mi[h] * mj[h] == mu0[h] * mij[h], "likelihood identity")
                    idn += 1
    print(f"  identity mu_i(h) mu_j(h) = mu_0(h) mu_ij(h): {idn} exact leaf checks (random games, history-dependent"
          f" reference rows, random pure strategies)")
    stats = {"ratio": (Fr(0), None, None, None, None), "zero": 0, "sets": 0}
    for n, H, games, kmax in ((2, 1, 15, 8), (2, 2, 15, 8), (3, 1, 10, 6), (3, 2, 4, 4)):
        for gi in range(games):
            pg = random_prefix_game(rng, n, H)
            mu0 = pg.law([None] * n)
            pos = sorted((h for h in pg.leaves if mu0[h] > 0), key=lambda h: mu0[h])
            zero = [h for h in pg.leaves if mu0[h] == 0]
            choices = []
            for k in range(1, kmax + 1):
                choices.append(("random", rng.sample(pg.leaves, min(k, len(pg.leaves)))))
            choices.append(("rarest", pos[:kmax]))
            if zero:
                choices.append(("zero-mass", zero[:kmax]))
                choices.append(("mixed", (zero[:kmax // 2] + pos[:kmax - kmax // 2])))
            for name, A in choices:
                if A:
                    check_attribution(pg, A, f"N={n} H={H} game {gi} {name}", stats)
    r, tag, opt, mass, size = stats["ratio"]
    print(f"  {stats['sets']} sets A in random games (N = 2, 3; H = 1, 2; 2 states; 2 actions; |A| <= 8):"
          f" best label error^2 <= (N-1)^2 mu_0(A) in every case; {stats['zero']} sets of honest mass 0 are"
          f" attributed without error")
    print(f"  largest ratio (best error)^2 / ((N-1)^2 mu_0(A)) = {r} (about {float(r):.4f}) in {tag}"
          f" (|A| = {size}, error {opt}, mu_0(A) = {mass})")


def main():
    t0 = time.time()
    print("Exact computations for the finite public-controller theorem (Python "
          + ".".join(map(str, sys.version_info[:3])) + ")")
    part_a()
    part_c()
    part_b()
    part_d()
    print(f"PASS: {CHECKS[0]} exact checks")
    sys.stderr.write(f"time {time.time() - t0:.1f} s\n")


if __name__ == "__main__":
    main()
