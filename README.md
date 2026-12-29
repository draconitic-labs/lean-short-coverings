# Congruence coverings in a fixed-ratio interval

**The answer to [Erdős 27](https://www.erdosproblems.com/27) is no.** Fix a real number $C>1$. Even if we choose the residues to maximize coverage, one residue per distinct modulus in $[N,CN]$ leaves a positive fraction of the integers uncovered for all sufficiently large $N$. That fraction is bounded away from zero uniformly in $N$.

[Read the finite argument](Proof.md) or jump to [the Lean statement and proof](Cover/Main.lean#L100-L114).

For example, for the moduli $N+1$ through $2N$, a choice of residues can leave at most half the integers uncovered. For every $ε>0$, once $N$ is large enough, **every** choice leaves at least $1/2-ε$ uncovered.

## What Lean checks

| Theorem | Result |
| --- | --- |
| [`Cover.erdos_27`](Cover/Main.lean#L101) | Negates the proposed fixed-width almost-covering property, with both endpoints included. |
| [`Cover.uniform_gap`](Cover/Main.lean#L83) | For integer $B$, the uncovered fraction is at least $e^{-2B}/2$ for large $N$ throughout $[N,BN]$. |
| [`Cover.density_period`](Cover/Period.lean#L68) | Every positive common period gives the natural density exactly. |
| [`Cover.comparison`](Cover/Sharp.lean#L92) | For any subset of allowed moduli, the independent-choice product bounds the best possible residual density from above. An explicit error gives a lower bound too. |
| [`Cover.limiting_gap`](Cover/Interval.lean#L29) | For each integer $B≥1$, the optimal residual density on $N<n≤BN$ tends to $1/B$. |

Here $S$ is a finite set of naturals, so a modulus cannot occur twice. A function $a$ assigns the residue, used only modulo its argument. Natural residues represent every possible congruence class. The lower bound on $N$ excludes modulus zero. Density is the limit of counts in $[0,M)$ divided by $M$.

## Reproduce the proof

Use [Lean 4.36.0](lean-toolchain). The [manifest](lake-manifest.json) pins Mathlib at [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit prints the axiom dependencies. Each theorem listed there uses `propext`, `Classical.choice` and `Quot.sound`. For an additional kernel replay run `lake env leanchecker-paranoid --fresh Cover`.

### Optional test with the upstream density definition

[The test](tests/WithDensity.lean) imports the density library from Formal Conjectures. It proves that the definitions agree and instantiates the theorem with the upstream one. The problem file with its open proof placeholder is never imported. These steps assume a POSIX shell and start in the root of this checkout after the main build.

```sh
FC=$(mktemp -d)
git clone https://github.com/google-deepmind/formal-conjectures.git "$FC"
git -C "$FC" checkout --detach d3dbc6f0a6e87ee69238d653b045db30ca5a6c63
(cd "$FC" && lake exe cache get && lake build FormalConjecturesForMathlib.Data.Set.Density)
lake env sh -c 'export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH"; lean tests/WithDensity.lean' _ "$FC"
```

## Sources and credit

Michael Filaseta, Kevin Ford, Sergei Konyagin, Carl Pomerance and Gang Yu solved the mathematical problem. See [*Sieving by large integers and covering systems of congruences*, Theorem B](https://arxiv.org/pdf/math/0507374#page=5). Their paper allows the width to grow with $N$. This project treats fixed width.

[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/27.lean) records an [earlier Lean proof by plby](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos27.lean#L2157). This repository contains an independent formalization by Draconitic Labs. It makes no claim to priority over that work.
