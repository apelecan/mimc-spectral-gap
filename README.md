# On the Approximate $t$-Wise Independence of MiMC

[Read the paper](MiMC-revised.pdf) · [LaTeX source](MiMC-revised.tex) · [Verify the proof](#verify-the-proof)

This repository formalizes the round bounds for cubic MiMC (Theorem 1) in [MiMCRounds.lean](MiMCRounds.lean). The proof uses the spectral gap bound (Proposition 5), called **Theorem A** in [TheoremA.lean](TheoremA.lean). Here $k$ denotes the tuple length, written $t$ in Theorem 1.

**Theorem A.** For every fixed $0 < \beta < 1/4$, the two-round averaging operator of cubic MiMC contracts the squared $L^2$ norm of every mean-zero function by a constant factor, uniformly over all sufficiently large admissible finite fields and all tuple lengths $1 \le k \le q^\beta$. An additive subgroup condition extends the result to exponents below $1/3$.

## Theorem 1 — approximate k-wise independence

There are absolute constants $\beta_0>0$ and $C_0>0$ such that for **every prime power** $q\equiv 2\pmod 3$, every integer $1\le k\le q^{\beta_0}$, and every $0<\varepsilon<1$, cubic MiMC with **independent, uniformly random round keys** is $\varepsilon$-close to $k$-wise independent after

```math
O\left(k\log q+\log(1/\varepsilon)\right)
```

rounds. More precisely, write $F_r$ for the permutation obtained by composing $r$ rounds, using the same sequence of round keys for every input. For any distinct $x_1,\ldots,x_k\in\mathbb F_q$ and every integer $r\ge C_0(k\log q+\log(1/\varepsilon))$,

```math
d_{\mathrm{TV}}\left(
  \mathcal L\big(F_r(x_1),\ldots,F_r(x_k)\big),
  \mathrm{Unif}(\Omega_k)
\right)\le\varepsilon,
```

where $\Omega_k$ is the set of ordered $k$-tuples of distinct field elements. A uniformly random permutation sends the same inputs to a uniform element of $\Omega_k$.

In particular, **$O(k\log q)$ rounds suffice for $\varepsilon=q^{-k}$**.

**Which exponents are covered?** The all-field statement gives an implicit absolute exponent $\beta_0$. For any fixed $0<\beta<1/4$, including $\beta=0.24$, the same round bound holds for $k\le q^\beta$ once $q$ is sufficiently large, with a constant depending only on $\beta$. The [subgroup condition in Theorem A](#theorem-a) extends this conclusion to fixed $0<\beta<1/3$, with a constant depending on $\beta$ and $\nu$.

**Lean proof of Theorem 1.** [`mimc_rounds_all_fields`](MiMCRounds.lean#L296) proves the statement for every admissible field. For sufficiently large fields, [`mimc_rounds_general`](MiMCRounds.lean#L282) proves the range below $1/4$ and [`mimc_rounds`](MiMCRounds.lean#L265) also covers the subgroup condition. [`mimc_pairs`](MiMCRounds.lean#L220) gives a sufficient condition for every round count $r$, using the number of complete pairs $\lfloor r/2\rfloor$.

## The walk

Let $\mathbb F_q$ be a finite field and $1\le k\le q$. We call it **admissible** if $q \equiv 2 \pmod{3}$, so cubing permutes the field. The states are ordered tuples of distinct elements,

```math
\Omega_k = \{(x_1,\ldots,x_k) \in \mathbb F_q^k : x_i \ne x_j \text{ whenever } i \ne j\}.
```

One round draws a uniform $a \in \mathbb F_q$ and applies $R_a(x)_i = (x_i+a)^3$ to every coordinate. **All coordinates share the same shift.** The next round draws an independent uniform shift $b$. If $P_k$ averages one round, then for $f \colon \Omega_k \to \mathbb R$,

```math
(P_k^2 f)(x) = \frac{1}{q^2}\sum_{a,b \in \mathbb F_q}
f\!\left(\left(((x_i+a)^3+b)^3\right)_{i=1}^k\right).
```

The **two-round squared singular gap**, written $g_k$ in the paper, is

```math
\gamma_k(q) = 1 -
\sup_{\substack{f \ne 0 \\ \sum_{x \in \Omega_k} f(x)=0}}
\frac{\sum_{x \in \Omega_k} \bigl((P_k^2 f)(x)\bigr)^2}
     {\sum_{x \in \Omega_k} f(x)^2}.
```

In Lean, `Fin k ↪ α` represents $\Omega_k$ and `1 - squaredSingular hq k` represents $\gamma_k(q)$. See [the round formula](MiMCLongLists.lean) and [the definition of the gap](SingularA.lean).

## Theorem A

**All sufficiently large admissible fields** ([`theorem_A_general`](TheoremA.lean#L45)). Fix a real number $0 < \beta < 1/4$. There exist $c = c(\beta) > 0$ and $Q = Q(\beta) \in \mathbb N$ such that, for every admissible finite field of size $q \ge Q$ and every integer $1 \le k \le q^\beta$,

```math
\gamma_k(q) \ge c.
```

The same constants work for every characteristic, extension degree and tuple length in this range.

**Full statement with the subgroup extension** ([`theorem_A`](TheoremA.lean#L32)). Fix real numbers $0 < \beta < 1/3$ and $\nu > 0$. There exist $c = c(\beta,\nu) > 0$ and $Q = Q(\beta,\nu) \in \mathbb N$ such that for every admissible finite field of size $q \ge Q$, the bound $\gamma_k(q) \ge c$ holds for every integer $1 \le k \le q^\beta$ whenever either of the following conditions holds.

- $\beta < 1/4$.
- There exists an additive subgroup $H \le (\mathbb F_q,+)$ satisfying both inequalities below.

```math
q^{\beta+\nu} \le |H|
\qquad\text{and}\qquad
q^\beta |H|^2 \le q^{1-\nu}.
```

The subgroup may depend on the field. [`RangeA`](ParamA.lean) is the disjunction of these two conditions.

**Equivalent energy bound** ([`theorem_A_energy`](TheoremA.lean#L56)). Under the same hypotheses as the full statement, there exist $c>0$ and $Q$ with the same parameter dependence such that every real function $f$ on $\Omega_k$ with $\sum_{x \in \Omega_k} f(x)=0$ satisfies

```math
\sum_{x \in \Omega_k} \bigl((P_k^2 f)(x)\bigr)^2
\le (1-c) \sum_{x \in \Omega_k} f(x)^2.
```

**Scope.** Theorem A gives an existence bound for sufficiently large fields. It supplies no numerical values for $c$ or $Q$ and does not cover the full range $1 \le k \le q-2$.

<details>
<summary>Lean signatures of the three spectral gap statements</summary>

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

## How the gap proof works

The proof [symmetrizes the two-round operator](TupleGapA.lean) by forming $P_k^2(P_k^2)^{\ast}$. It studies [functions of a random permutation](GapA.lean) that depend on at most $k$ specified images. When the gap drops strictly from length $k-1$ to $k$, [LiftA.lean](LiftA.lean) gives an eigenfunction whose sum over the valid completions of any one coordinate vanishes.

The proof splits the coordinates into two groups and arranges the function values in a matrix. Some components of the square roots of the row and column Gram matrices can involve **more than $k$ labels**. This is why an induction using only shorter lengths would miss part of the comparison.

- [FixedLengthsA.lean](FixedLengthsA.lean) first gives a positive bound for each fixed length.
- If the uniform bound fails, [MinA.lean](MinA.lean) selects a length by minimizing $(g_j+\zeta)/w(j)$ over lengths $j$ with $w(j)>0$. Here $\zeta>0$ is a fixed shift and $w$ decreases with $j$. This gives a strict drop and a comparison with both shorter and longer lengths.
- [SampleFromHeatA.lean](SampleFromHeatA.lean) and [MeansA.lean](MeansA.lean) help bound the parts of the two Gram matrix square roots that are invariant under relabeling.
- [EraseA.lean](EraseA.lean) uses the row and column estimates to rule out a small gap at the selected length. [CloseA.lean](CloseA.lean) and [ShortListsA.lean](ShortListsA.lean) combine these estimates with the fixed-length bounds.
- [TupleGapA.lean](TupleGapA.lean) and [SingularA.lean](SingularA.lean) transfer the bound to ordered tuples. [MiMCRounds.lean](MiMCRounds.lean) then converts it into the round bounds in Theorem 1.

## How the spectral gap gives Theorem 1

**From the gap to total variation.** Fix an admissible field and a tuple length in either range of Theorem A. Let $\pi_k$ be uniform on $\Omega_k$ and put $N=|\Omega_k|\le q^k$. For a fixed starting tuple, let $\mu_r$ be the law after $r$ rounds and put $v_r=\mu_r-\pi_k$.

The [energy bound](TheoremA.lean#L56) says that $P_k^2$ contracts the squared norm of mean-zero functions by a factor of at most $1-c$. The adjoint has the same norm on this subspace, so $v_{r+2}=(P_k^2)^{\ast}v_r$ satisfies the same bound. Since $\sum_y v_0(y)^2=1-1/N\le 1$ and $1-c\le e^{-c}$, iteration and Cauchy–Schwarz give

```math
4d_{\mathrm{TV}}(\mu_{2m},\pi_k)^2
\le N\sum_y v_{2m}(y)^2
\le N e^{-cm}.
```

One more round averages permutations and cannot increase total variation. With $m=\lfloor r/2\rfloor$, it therefore [suffices](MiMCRounds.lean#L220) that

```math
c\lfloor r/2\rfloor\ge k\log q+2\log(1/\varepsilon).
```

Write $L=k\log q+\log(1/\varepsilon)\ge\log 2$ and $C_{\ast}(c)=4/c+2/\log 2$, using natural logarithms. If $r\ge C_{\ast}(c)L$, then $2\lfloor r/2\rfloor\ge r-1\ge 4L/c$, which implies the displayed condition. This proves the large-field bounds.

**Removing the field-size threshold.** Take $\beta=0.24$ in the [unconditional large-field bound](MiMCRounds.lean#L282) and let $C,Q$ be the resulting constants. Set

```math
Q_{\ast}=\max\{Q,2\},\qquad
\beta_0=\min\left\{0.24,\frac{\log 2}{\log Q_{\ast}}\right\},\qquad
C_0=\max\{C,C_{\ast}(1)\}.
```

For $q\ge Q$, the bound applies since $k\le q^{\beta_0}\le q^{0.24}$. For $q<Q$, we have $k\le q^{\beta_0}<2$, so $k=1$. One round already gives a uniform output because the key is uniform and cubing permutes the field. The [one-coordinate gap](GapOneA.lean#L46) is therefore $1$, and the same estimate applies with $c=1$. This proves the [all-field assertion](MiMCRounds.lean#L296) with absolute constants $\beta_0$ and $C_0$.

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
