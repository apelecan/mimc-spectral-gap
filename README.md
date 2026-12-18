# Theorem A for cubic MiMC

This project proves a uniform lower bound on the two-round squared singular gap for short lists. It uses Lean 4.24.0 and mathlib v4.24.0.

## Check the proof

With Elan and Git installed, open a terminal in the extracted folder containing `lakefile.toml` and run

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true TheoremA.lean
```

The first two commands download the pinned dependencies and mathlib's compiled files. The last command checks the statements again and prints their axioms. For each theorem the list should consist of `propext`, `Classical.choice`, and `Quot.sound`. The included `audit.log` records the source checks for this release.

## What Lean proves

Write q for the cardinality of a finite field with q mod 3 = 2. A state is an injection from Fin k into the field, so order matters and labels are distinct. A round adds one uniform shift to all entries and cubes them. The second round uses a fresh independent shift. For the averaging operator P of one round, the gap is 1 minus the squared norm of P² on mean-zero functions with the uniform L² norm.

All three public declarations are in `TheoremA.lean`, in the namespace `MiMC.Envelope`.

- `theorem_A_general` gives a positive constant c and a threshold Q for every fixed 0 < β < 1/4. For every admissible q ≥ Q and every integer 1 ≤ k ≤ q^β, the gap is at least c.
- `theorem_A` also handles 0 < β < 1/3 when a fixed ν > 0 and an additive subgroup H satisfy q^(β+ν) ≤ |H| and q^β |H|² ≤ q^(1−ν). The constants can depend on β and ν.
- `theorem_A_energy` expresses the conclusion directly as a finite sum inequality on every centered real function F. The sum of squares of its two-round averages is at most (1−c) times the sum of squares of F.

The theorem is asymptotic in the field size. It does not claim a constant gap through k = q−2. It assumes no stabilization of eigenvalues.

## Where to look

1. `MiMCLongLists.lean` gives the explicit two-round formula in `twoRounds_apply`. `SingularA.lean` defines the squared singular value by a Rayleigh quotient. `TupleGapA.lean` transfers the permutation inequality to lists.
2. `CloseA.lean` selects the most unfavorable length. `ShortListsA.lean` applies that comparison uniformly to admissible fields. `FixedLengthsA.lean` handles bounded lengths by induction.
3. `AttainA.lean`, `EigenA.lean` and `LiftA.lean` turn a strict gap drop into a normalized eigenfunction with zero sum in each coordinate.
4. `EraseADilation.lean` uses a symmetric block matrix to compare both Gram roots at once. `EraseA.lean` proves the shortening contradiction. `MeansA.lean` bounds the mass lost when centering the two roots.
5. `SampleFromHeatA.lean` bounds matches between two walks conditioned on common answers. Its inputs include `InitialA.lean`, `HeatIterA.lean`, `HeatStepA.lean`, `TentA.lean`, and `IncA.lean`.

Lake determines the compilation order from the imports.
