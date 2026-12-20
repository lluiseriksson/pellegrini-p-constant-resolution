# Complete Disproof of Pellegrini's Conjectures on Irreducible p-Constant Characters

Author: Lluis Eriksson
License: MIT

This repository contains the paper, exact zero-float algebraic verifier,
high-precision `mpmath` cross-check, test suite, figures, and Pure-Init
Lean 4.36.0 formal verification resolving Conjectures 1 and 2 of
M. A. Pellegrini, *Irreducible p-constant characters of finite reflection groups*,
J. Group Theory 20 (2017), 911 to 923 (arXiv:1606.01888).

## Main Results

1. **Theorem A (Minimal characteristic-2 counterexample):**
   The Frobenius group $G_1 = \mathbb{F}_{64} \rtimes (C_7 \rtimes C_9)$ of order
   $4032$ admits six irreducible $2$-constant characters of degree $3$ with
   constant value $c_\chi = +3 > 1$. Moreover, $4032$ is the exact minimum order
   of any finite group admitting an irreducible $2$-constant character $\chi$
   with $2 \mid |\ker \chi|$ and $|c_\chi| > 1$.

2. **Theorem B (Non-homocyclic abelian Sylow $p$-subgroups for every prime $p$):**
   For every odd prime $p$ and every non-constant tuple $e_1 \ge \cdots \ge e_r \ge 1$,
   the group $\prod_i (C_{p^{e_i}})^2 \rtimes Q_8$ admits an irreducible
   $p$-constant character with $c_\chi = +2$ (minimal example at $p=3$, order $5832$).
   For $p = 2$, the Galois-ring construction $\prod_i \mathrm{GR}(2^{e_i}, 6) \rtimes (C_7 \rtimes C_9)$
   gives $c_\chi = +3$ (minimal non-homocyclic example at order $16{,}515{,}072$).

3. **Theorem C (Non-abelian Sylow $p$-subgroups):**
   For $p = 2$, a special $2$-group $P$ of order $2^{12}$ (class $2$, exponent $4$)
   yields $G_3 = P \rtimes (C_7 \rtimes C_9)$ of order $258{,}048$ with $c_\chi = +3$.
   For every prime $p \equiv 1 \pmod{21}$ (smallest $p = 43$), the free class-$2$
   exponent-$p$ group $F_2(3, p)$ of order $p^6$ yields a Frobenius group of order
   $63 p^6$ with non-abelian Sylow $p$-subgroup and $c_\chi = +3$.

4. **Theorem D (Perfect groups, Conjecture 2):**
   Via an explicit Hurwitz-icosian embedding $2I \cong \mathrm{SL}_2(5) \hookrightarrow \mathrm{SL}_2(R_e)$,
   we construct perfect Frobenius groups for every prime $p \ge 7$ and every tuple
   $e_1 \ge \cdots \ge e_r \ge 1$ admitting irreducible $p$-constant characters with
   $c_\chi \in \{2, 3, 4, 5, 6\}$ and non-homocyclic Sylow $p$-subgroups whenever
   $e_1 > e_r$.

## Reproducing All Checks

```bash
python scripts/check_ast.py src/verify_pconstant.py
python src/verify_pconstant.py
python src/check_mpmath.py
pytest -W error -v
python scripts/check_tex_parity.py
cd lean && lake build && lake env leanchecker --fresh PellegriniPConstant
```
