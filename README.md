# Finite Memory in Public Recursive Games

Tohid Atashbar. Version v1.0, 11 December 2026. Not yet peer reviewed.

Archived on Zenodo: https://doi.org/10.5281/zenodo.25106140 (all versions). Version 1.0: https://doi.org/10.5281/zenodo.25106141 .

## What this is

A paper (`paper/finmem.pdf`, with its LaTeX source `paper/finmem.tex`) and two programs that compute its
examples and check finite instances of its statements, with their saved outputs.

- `paper/`: the paper and its source.
- `code/`: two Python programs and `README.md`, which describes every program.
- `code/outputs/`: the saved output of each program.

## Summary

The paper studies finite recursive games with publicly observed actions: finitely many players, states and
actions; at each date the players choose actions simultaneously, and the executed action tuple and the next
state are observed by all; nothing is paid while play continues; when play settles, a bounded payoff vector
and a mark from a finite alphabet are drawn; if play never settles, the players receive a fixed payoff vector.
A finite public controller is a profile in which a public mode with finitely many values, updated
deterministically by the observed actions and states, selects for each player a mixed action, drawn with the
player's own coin.

Main result (Theorem 1). For every strategy profile and every accuracy eta > 0 there is a finite public
controller whose outcome law is within eta of that of the profile in total variation, whose payoffs are
within eta, and whose best-response value for every player, against unrestricted deviations, is within eta
from above and from below. Play may never settle with positive probability, a best response may be to stay
in play forever, and no bound on the settlement date is assumed. In particular an e-equilibrium is
approximated by (e + 2 eta)-equilibria that are finite public controllers.

The proof uses three tools: a finite punishment of each player by independent opponents (Lemma 4.1); a
deterministic rule that attributes a rare public history to a deviator (Lemma 5.1, a form of Theorem 2.6 of
Alon, Gunby, He, Shmaya and Solan, Annals of Applied Probability 2024, whose proof it follows); and finite
continuations that never settle, built from a path of the profile or of a selected deviation (Lemma 6.5).

Further results: an extension to finitely many selected deviations of each player, whose outcome laws are
also preserved (Proposition 8.4); exact evaluation of a finite public controller by absorbing Markov chains
and, for best responses, by a linear program with a constraint on the states from which play can stay live
forever (Proposition 9.1); with rational data, finite public controllers with rational rows suffice, and
problems given by finitely many strict polynomial inequalities in mark probabilities, payoffs and
best-response values are semidecidable (Corollary 9.2). Examples show that copying a profile up to a date and
then punishing can lower a best-response value by a whole unit, that the attribution step fails when the
executed actions are hidden, and that an independent punishment may leave play live forever with positive
probability.

Earlier work. When play ends almost surely under every profile (stopping games), copying a profile for a long
time and then switching to memoryless play preserves payoffs and deviation values (Brice, Henzinger and
Thejaswini, arXiv 2607.24219, Lemma 6). For quitting games, compression of profiles with explicit rates is in
the notes of E. Gershuni (GitHub elazarg/UniformEquilibrium) and in Section 8 of "Private Memory Tradeoffs in
Quitting Games" (doi:10.5281/zenodo.25078036). A stronger form of the punishment lemma is in the companion
paper "When Punishments Need Memory in Controlled Stochastic Games". The paper adds the case in which play may
never settle with positive probability, and the preservation of best-response values in both directions
there.

What is not claimed. The paper does not prove existence of approximate equilibria; the input is a given
profile. It gives no explicit bound on the number of modes in terms of eta and no rate. The incentive statement
concerns best responses at the start of the game, not subgame perfection. The executed actions must be
publicly observed. Profiles are in independent strategies, and no public randomization device is used. The
semidecision concerns strict inequalities only. The programs compute examples and finitely many instances;
the general statements rest on the written proofs. The results have not yet been peer reviewed.

## How to run

The programs need Python 3.8 or later and use only the standard library. `code/README.md` gives the command
of each program, the statements of the paper that it supports and the output that it prints. Run every
command from the folder `code/`:

- `python3 check_controller_examples.py` (about 35 s) computes the examples of Section 8 and checks the
  attribution bound of Lemma 5.1 on them.
- `python3 finite_controller_exact.py` (about 5 minutes) recomputes the examples by other methods, compares
  the linear program of Proposition 9.1 with enumeration of stationary policies on 360 random games, and
  checks Lemma 5.1 on 426 small instances.

All checks are exact (Python fractions). The saved outputs are in `code/outputs/`.

To build the paper, run `pdflatex finmem.tex` three times in `paper/`. The reference list is written out in
the source, so no bibliography program is needed.

## How this work was carried out

The modeling work in this paper was carried out by the author with the use of two AI systems, Claude Fable 5.2
(Anthropic) and Astra 6.2 (OpenAI), inside his own AI modeling tool, Economic Modeling Studio ("The Studio"),
https://github.com/tatashbar/Economic-Modeling-Studio, under the author's direction and step-by-step guidance;
see the section of that name in the paper. The author has read the statements of the results and followed the overall structure of the proofs, but has not checked every argument line by line. The line-by-line verification was delegated to separate AI-assisted checks of the arguments, with corrections where needed. The author is responsible for the content and for any errors.

The views expressed are those of the author and do not necessarily represent the views of the IMF, its Executive
Board, or IMF management.

## Licence

Paper, saved outputs and text: CC BY 4.0. Programs: MIT License. See `LICENSE`.

## How to cite

Atashbar, T. (2026). *Finite Memory in Public Recursive Games.* Version 1.0, 11 December 2026. https://doi.org/10.5281/zenodo.25106140 (all versions); https://github.com/tatashbar/finite-memory-public-recursive-games.

> This repository is part of the **experiments** I run in [my AI Studio](https://github.com/tatashbar/Economic-Modeling-Studio) using different AI models. I choose each problem, propose an approach, and guide the work step by step. I follow the main reasoning and decide whether to accept it, reject it, or suggest an alternative. I generally review the text and code at a high level, looking more closely when needed. So if you ask me about a specific detail later, I'll probably need to revisit it to refresh my memory. Any errors are mine. The results have not yet been peer reviewed.
