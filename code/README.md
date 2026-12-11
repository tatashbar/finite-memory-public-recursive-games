# Programs for the paper on finite memory in public recursive games

This folder contains the programs for the finite computations behind the paper "Finite Memory in Public
Recursive Games". The theorem, the lemmas, the propositions and the corollaries rest on the written proofs;
the programs compute the examples of Section 8, the evaluation of finite controllers described in Section 9
(Proposition 9.1), and small instances of Lemma 5.1. The output of each program, as printed by the command
given below, is in the subfolder `outputs`, in the file `outputs/<name>.txt`; the first line of each output
file is the command.

In the programs the action W of Example 8.1 is called N, and the game of Example 8.1 is called the N/G/F
game. Its marks g and f are called Gate and Force. The three-player game of Example 8.3 is called the L/R
game. In the printed lines of `finite_controller_exact.py` the word "honest" means prescribed play:
every player follows the profile or controller, with no deviation (as in "honest law" or "honest mass").

## Requirements and how to run

- Python 3.11.0 was used for the saved outputs; any Python 3.8 or later should do. Both programs use only the
  standard library (`fractions`, `itertools`, `collections`, `random`, `sys`, `time`). No program reads the
  network, reads or writes a file; everything is printed to the screen.
- Run every command from this folder. The arithmetic is exact throughout: every probability, payoff and value
  is a Python `Fraction`, and every test is an exact comparison. A failed test stops the program with an
  `AssertionError`; the last line `PASS ...` is printed only if every test held.
- The times below are those of one core of a personal computer.

## check_controller_examples.py

Command: `python3 check_controller_examples.py`. Run time: about 35 s. Expected last lines: `PASS 62305 exact
assertions` and the count of tests per group.

For the one-state game of Example 8.1 with actions N, G, F (reference: fair N/G for both players) it checks,
for H = 1 and 2 and every pair of pure adaptive prefix strategies of the two players, the identity
mu_1(h) mu_2(h) = mu_0(h) mu_12(h) at every live history of length H (the identity in the proof of
Lemma 5.1) and that the live mass at length H under the reference is (3/4)^H. For two sets A (all live words of length H;
the single all-N word) it finds the best deterministic label map against every pure prefix strategy and
checks that its error is at most sqrt(mu_0(A)) (Lemma 5.1 with N = 2); on the all-N word the error is exactly
(1/2)^H, so the bound holds with equality (Example 8.1(g)). It checks that, if the applied labels are erased,
both always-N deviations put mass 1 on the same live word (Example 8.2). It evaluates exactly, as absorbing
Markov chains with the Never outcome on the states that cannot settle, the reference, the controller "copy H
dates, then F,F" and a controller "copy H dates, then N,N, with a switch to F against a player who leaves N":
for H = 1 to 4 the mark law of each controller differs from the reference by (3/4)^H in total
variation, and for H = 2 the best-response values (computed by enumerating deterministic stationary
deviations, with a check of the Bellman optimality conditions) are 0 for the reference, -1 for the F,F
controller and 0 for the N,N controller. It checks that a self-loop with terminal chance p settles with
probability 1 for p = 1/3, 1/17, 1/1009 and never for p = 0 (the remark after Corollary 9.2), and for the
three-player example of Example 8.3 it checks z <= 1/4 and z + (1-z)/5 <= 2/5 on a grid of opponent
probabilities (denominators 2, 4, 12) and computes settlement 2/5, Never 3/5 and the tester value -2/5 for
fair independent opponents.

The printed lines with fixed numbers (the line on the N/G/F game at H = 2, the support line and the L/R line)
are fixed text; each number in them is established by a test of the program before it is printed. The lines
`H=1: ...` and `H=2: ...` and the counts are computed.

## finite_controller_exact.py

Command: `python3 finite_controller_exact.py`. Run time: about 4 to 5 minutes (Part D, Lemma 5.1, takes
about 100 s). Expected last line: `PASS: 504239 exact checks`. The run time is written to the error stream,
not to the output.

A second computation, written separately from `check_controller_examples.py` and with different methods. It
contains a general exact evaluator of a finite public controller in a finite recursive game: the mark
law and payoffs under prescribed play are found from the chain on (state, public mode), with the live states of closed
communicating classes given the Never outcome and a linear system for the other states; the best-response
value of each player is computed in the product MDP of state and public mode in two ways, by enumerating all
deterministic stationary policies (asserting that one policy attains the maximum at every state) and by the
linear program of Proposition 9.1(b) (Never payoff subtracted, the constraint v >= 0 on the greatest
sure-Never set), solved by an exact two-phase simplex method with Bland's rule; every linear-program solution
is certified by an exact primal and dual feasible pair with equal values.

- Part A (Section 8). N/G/F game (Example 8.1): live mass (3/4)^H under prescribed play (H = 1 to 6); best-response value 0
  against the reference, attained by always N with Never mass 1; the linear program without the sure-Never
  constraint would give -1; the minimizing value -1; with erased labels (Example 8.2) both always-N deviations
  put mass 1 on one word, so every classifier errs with probability at least 1/2 against one of them.
  Three-player example (Example 8.3): from L, settlement 2/5 and Never 3/5 against several tester rows,
  renewal probability 3/8, tester value -2/5; for stationary independent opponents (p, q) on a grid of
  twelfths the tester value is -2z/(1+z) with z = min(pq, (1-p)(1-q)) <= 1/4, smallest at p = q = 1/2; one
  step of the operator T of Lemma 4.1 fixes v(L) = -2/5 on the grid; a shared fair bit gives -2/3.
- Part C (illustration of Theorem 1 and Example 8.1(d), (e)). The reference against "copy H dates, then N,N"
  and "copy H dates, then F,F" for H = 1 to 6, 10, 20: total variation of the mark law (3/4)^H for
  both; payoff error (3/4)^H and 0; best-response values (0, 0) and (-1, -1) (both methods up to
  H = 6, the linear program for H = 10 and 20).
- Part B (Section 9). 360 random games with random two-mode public controllers (2 or 3 players, 2 or 3
  states, 2 or 3 actions, Never payoff above, below or among the terminal payoffs): enumeration and linear
  program agree at every product state; the payoffs under prescribed play agree with a one-action linear program; the cases
  include best responses that keep positive Never mass, best responses that settle although staying live
  forever was possible, and 43 cases where dropping the sure-Never constraint changes the answer. Also the
  N/G/F game with Never payoff -2 and the self-loop with terminal chance p.
- Part D (Lemma 5.1). For the all-N word of the N/G/F game the best label error is (1/2)^H = sqrt(mu_0(A)),
  so the bound holds with equality (H = 1 to 4). In random two-state games with history-dependent reference
  rows it checks the identity mu_i mu_j = mu_0 mu_ij at every leaf for random pure strategies, checks the
  dynamic program for the worst pure prefix strategy against enumeration, and for 426 sets A (N = 2 and 3,
  H = 1 and 2, |A| <= 8) computes the best deterministic label map against the worst pure unilateral prefix
  strategy and checks (best error)^2 <= (N-1)^2 mu_0(A); the largest ratio found is 2/3.

The pseudo-random instances come from `random.Random` with fixed seeds, so the output is the same at every
run.

## What the programs do not show

Theorem 1, Lemma 4.1 (finite independent punishment), Lemma 5.1 for general games, Lemmas 6.5 and 6.7 (safe
continuations on recurrent states and good prefixes), the two-sided estimates of Section 7, Proposition 8.4,
Corollary 9.2 (rational rows and semidecidability), Corollary 9.3 (the size bound), and the infimum over
history-dependent opponent profiles in Example 8.3 rest on the written proofs. The programs compute the
examples and finitely many instances only.
