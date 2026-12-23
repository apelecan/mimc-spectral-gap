# On the Approximate $t$-Wise Independence of MiMC

[Read the paper](MiMC-revised.pdf) · [LaTeX source](MiMC-revised.tex) · [Verify the proof](#verify-the-proof)

This repository formalizes the round bounds for cubic MiMC (Theorem 1) in [MiMCRounds.lean](MiMCRounds.lean). The proof uses the spectral gap bound (Proposition 5), called **Theorem A** in [TheoremA.lean](TheoremA.lean). The README writes $k$ for the paper's tuple length $t$.

**Theorem A.** For every fixed $0 < \beta < 1/4$, two rounds of cubic MiMC contract the squared $L^2$ norm of every mean-zero function by a constant factor, uniformly over all sufficiently large admissible finite fields and all tuple lengths $1 \le k \le q^\beta$. An additive subgroup condition extends the result to exponents below $1/3$.

## Corollary — approximate k-wise independence for every admissible field

There are absolute constants $\beta_0>0$ and $C>0$ such that for **every prime power** $q\equiv 2\pmod 3$, every integer $1\le k\le q^{\beta_0}$, and every $0<\varepsilon<1$, cubic MiMC with **independent, uniformly random round keys** is $\varepsilon$-close to $k$-wise independent after

$$
O\left(k\log q+\log(1/\varepsilon)\right)
$$

rounds. More precisely, write $F_r$ for the permutation obtained by composing $r$ rounds, using the same sequence of round keys for every input. For any distinct $x_1,\ldots,x_k\in\mathbb F_q$ and every integer $r\ge C(k\log q+\log(1/\varepsilon))$,

$$
d_{\mathrm{TV}}\left(
  \mathcal L\big(F_r(x_1),\ldots,F_r(x_k)\big),
  \mathrm{Unif}(\Omega_k)
\right)\le\varepsilon,
$$

where $\Omega_k$ is the set of ordered $k$-tuples of distinct field elements. A uniformly random permutation sends the same inputs to a uniform element of $\Omega_k$.

In particular, **$O(k\log q)$ rounds suffice for $\varepsilon=q^{-k}$**.

**Which exponents are covered?** The all-field statement gives an implicit absolute exponent $\beta_0$. For any fixed $0<\beta<1/4$, including $\beta=0.24$, the same round bound holds for $k\le q^\beta$ once $q$ is sufficiently large, with a constant depending only on $\beta$. The subgroup condition in Theorem A extends this conclusion to fixed $0<\beta<1/3$, with a constant depending on $\beta$ and $\nu$.

**Lean proof of the corollary.** [`mimc_rounds_all_fields`](MiMCRounds.lean#L296) proves the statement for every admissible field. For sufficiently large fields, [`mimc_rounds_general`](MiMCRounds.lean#L282) proves the range below $1/4$ and [`mimc_rounds`](MiMCRounds.lean#L265) also covers the subgroup condition. [`mimc_pairs`](MiMCRounds.lean#L220) gives the explicit bound for pairs of rounds.

<details>
<summary>Proof of the corollary</summary>

**Removing the field-size threshold.** Apply `theorem_A_general` with $\beta=0.24$. Let $c>0$ be its gap constant and increase its field-size threshold $Q$ to at least $2$ if necessary. Set

$$
\beta_0=\min\left\{0.24,\frac{\log 2}{\log Q}\right\}>0.
$$

If $q\ge Q$, then $k\le q^{\beta_0}\le q^{0.24}$, so the two-round squared singular gap is at least $c$. If $q<Q$, then $q^{\beta_0}<2$, forcing $k=1$. A single round makes one input exactly uniform because the key is uniform and cubing is a permutation.

**From the gap to a round bound.** For $q\ge Q$, put $N=|\Omega_k|=q(q-1)\cdots(q-k+1)$ and let $\pi_k$ be uniform on $\Omega_k$. The one-round transition operator $P_k$ preserves $\pi_k$. The density of a point mass relative to $\pi_k$, minus one, has $L^2(\pi_k)$ norm $\sqrt{N-1}$. Each pair of rounds acts on this centered density by the adjoint of $P_k^2$, which has the same centered operator norm as $P_k^2$, at most $\sqrt{1-c}$. After $2m$ rounds, Cauchy–Schwarz gives

$$
\max_{x\in\Omega_k} d_{\mathrm{TV}}\big(P_k^{2m}(x,\cdot),\pi_k\big)
\le \frac12\sqrt{N-1}\,(1-c)^{m/2}
\le \frac12\exp\!\left(\frac{k\log q-cm}{2}\right).
$$

Thus it suffices to take

$$
m=\left\lceil\frac{k\log q+2\log(1/\varepsilon)}{c}\right\rceil
$$

pairs of rounds, with natural logarithms. Additional rounds cannot increase the distance to stationarity. Since we fixed $\beta=0.24$, both $c$ and $Q$ are absolute constants.

</details>

## The walk

Let $\mathbb F_q$ be a finite field. We call it **admissible** if $q \equiv 2 \pmod{3}$, so cubing permutes the field. The states are ordered tuples of distinct elements,

$$
\Omega_k = \{(x_1,\ldots,x_k) \in \mathbb F_q^k : x_i \ne x_j \text{ whenever } i \ne j\}.
$$

One round draws a uniform $a \in \mathbb F_q$ and applies $R_a(x)_i = (x_i+a)^3$ to every coordinate. **All coordinates share the same shift.** The next round draws an independent uniform shift $b$. If $P_k$ averages one round, then for $f \colon \Omega_k \to \mathbb R$,

$$
(P_k^2 f)(x) = \frac{1}{q^2}\sum_{a,b \in \mathbb F_q}
f\!\left(\left(((x_i+a)^3+b)^3\right)_{i=1}^k\right).
$$

The **two-round squared singular gap** is

$$
\gamma_k(q) = 1 -
\sup_{\substack{f \ne 0 \\ \sum_{x \in \Omega_k} f(x)=0}}
\frac{\sum_{x \in \Omega_k} \bigl((P_k^2 f)(x)\bigr)^2}
     {\sum_{x \in \Omega_k} f(x)^2}.
$$

In Lean, `Fin k ↪ α` represents $\Omega_k$ and `1 - squaredSingular hq k` represents $\gamma_k(q)$. See [the round formula](MiMCLongLists.lean) and [the definition of the gap](SingularA.lean).

## Theorem A

**All sufficiently large admissible fields** ([`theorem_A_general`](TheoremA.lean#L45)). Fix a real number $0 < \beta < 1/4$. There exist $c = c(\beta) > 0$ and $Q = Q(\beta) \in \mathbb N$ such that, for every admissible finite field of size $q \ge Q$ and every integer $1 \le k \le q^\beta$,

$$
\gamma_k(q) \ge c.
$$

The same constants work for every characteristic, extension degree and tuple length in this range.

**Full statement with the subgroup extension** ([`theorem_A`](TheoremA.lean#L32)). Fix real numbers $0 < \beta < 1/3$ and $\nu > 0$. There exist $c = c(\beta,\nu) > 0$ and $Q = Q(\beta,\nu) \in \mathbb N$ such that for every admissible finite field of size $q \ge Q$, the bound $\gamma_k(q) \ge c$ holds for every integer $1 \le k \le q^\beta$ whenever either of the following conditions holds.

- $\beta < 1/4$.
- There exists an additive subgroup $H \le (\mathbb F_q,+)$ satisfying both inequalities below.

$$
q^{\beta+\nu} \le |H|
\qquad\text{and}\qquad
q^\beta |H|^2 \le q^{1-\nu}.
$$

The subgroup may depend on the field. [`RangeA`](ParamA.lean) is the disjunction of these two conditions.

**Equivalent energy bound** ([`theorem_A_energy`](TheoremA.lean#L56)). Under the same hypotheses as the full statement, there exist $c>0$ and $Q$ with the same parameter dependence such that every real function $f$ on $\Omega_k$ with $\sum_{x \in \Omega_k} f(x)=0$ satisfies

$$
\sum_{x \in \Omega_k} \bigl((P_k^2 f)(x)\bigr)^2
\le (1-c) \sum_{x \in \Omega_k} f(x)^2.
$$

**Scope.** Theorem A gives an existence bound for sufficiently large fields. It supplies no numerical values for $c$ or $Q$ and does not cover the full range $1 \le k \le q-2$.

<details>
<summary>Exact Lean signatures of all three theorems</summary>

The declarations below come from [TheoremA.lean](TheoremA.lean) in the namespace `MiMC.Envelope`. Proof bodies are omitted.

```lean
theorem theorem_A_general {β : ℝ} (hb : 0 < β) (hb4 : β < 1/4) :
    ∃ c : ℝ, 0 < c ∧ ∃ Q : ℕ,
    ∀ (α : Type) [Field α] [Fintype α] [DecidableEq α] (hq : Fintype.card α % 3 = 2),
      Q ≤ Fintype.card α → ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ (Fintype.card α:ℝ)^β →
      c ≤ 1 - squaredSingular hq k

theorem theorem_A {β ν : ℝ} (hb : 0 < β) (hb3 : β < 1/3) (hn : 0 < ν) :
    ∃ c : ℝ, 0 < c ∧ ∃ Q : ℕ,
    ∀ (α : Type) [Field α] [Fintype α] [DecidableEq α] (hq : Fintype.card α % 3 = 2),
      (β < 1/4 ∨ ∃ H : AddSubgroup α, (Fintype.card α:ℝ)^(β+ν) ≤ (Nat.card H:ℝ) ∧
        (Fintype.card α:ℝ)^β * (Nat.card H:ℝ)^2 ≤ (Fintype.card α:ℝ)^(1-ν)) →
      Q ≤ Fintype.card α → ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ (Fintype.card α:ℝ)^β →
      c ≤ 1 - squaredSingular hq k

theorem theorem_A_energy {β ν : ℝ} (hb : 0 < β) (hb3 : β < 1/3) (hn : 0 < ν) :
    ∃ c : ℝ, 0 < c ∧ ∃ Q : ℕ,
    ∀ (α : Type) [Field α] [Fintype α] [DecidableEq α] (hq : Fintype.card α % 3 = 2),
      RangeA α β ν → Q ≤ Fintype.card α →
      ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ (Fintype.card α:ℝ)^β →
      ∀ F : (Fin k ↪ α) → ℝ, (∑ x, F x) = 0 →
      (∑ x : Fin k ↪ α, ((∑ u, F (x.trans (twoRounds hq u).toEmbedding)) /
        Fintype.card (α × α))^2) ≤ (1-c) * ∑ x, F x^2
```

</details>

## How the proof works

The proof first [symmetrizes the two-round operator](TupleGapA.lean) by composing it with its adjoint. It then studies [how the gap changes](GapA.lean) as a function is allowed to observe more entries of a random permutation.

If observing one more entry makes the gap strictly smaller, a slow eigenfunction witnesses the drop. The proof splits its inputs into two groups and arranges the values in a matrix. Estimates on the rows and columns let the proof compare this slow function with functions of fewer entries. Applying the comparison at the worst length gives one bound for all lengths in the stated range.

- [FixedLengthsA.lean](FixedLengthsA.lean) proves the bound for each fixed length. [CloseA.lean](CloseA.lean) and [ShortListsA.lean](ShortListsA.lean) turn these bounds into a single uniform estimate by comparing lengths.
- [LiftA.lean](LiftA.lean) constructs the eigenfunction. [SampleFromHeatA.lean](SampleFromHeatA.lean) and [MeansA.lean](MeansA.lean) control the contributions lost when centering the two matrix square roots.
- [EraseA.lean](EraseA.lean) proves the comparison with shorter lengths. [TupleGapA.lean](TupleGapA.lean) transfers the estimate to ordered tuples, and [SingularA.lean](SingularA.lean) gives the squared singular gap.

## Verify the proof

The project uses [Lean 4.24.0](lean-toolchain) and [mathlib v4.24.0](lakefile.toml). With Elan and Git installed, run these commands from the repository root.

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true TheoremA.lean
lake env lean -DwarningAsError=true MiMCRounds.lean
```

The default build includes both proofs. The last two commands treat warnings as errors and print the axioms used by the seven declarations. The expected output is

```text
'MiMC.Envelope.theorem_A' depends on axioms: [propext, Classical.choice, Quot.sound]
'MiMC.Envelope.theorem_A_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'MiMC.Envelope.theorem_A_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'MiMC.Envelope.mimc_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'MiMC.Envelope.mimc_rounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'MiMC.Envelope.mimc_rounds_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'MiMC.Envelope.mimc_rounds_all_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The historical [audit log](audit.log) covers the 88 modules through Theorem A. The commands above also check the round bounds in `MiMCRounds.lean`.
