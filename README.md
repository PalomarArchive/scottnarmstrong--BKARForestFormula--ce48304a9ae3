# BKARForestFormula

A machine-checked **Lean 4** formalization of the
**Brydges–Kennedy–Abdesselam–Rivasseau (BKAR) forest interpolation formula**,
built on [`mathlib`](https://github.com/leanprover-community/mathlib4).

[![CI](https://github.com/scottnarmstrong/BKARForestFormula/actions/workflows/build.yml/badge.svg)](https://github.com/scottnarmstrong/BKARForestFormula/actions/workflows/build.yml)

## What this is

Let `V` be a finite vertex set and write `Edge V` for the edges of the
complete graph on `V` (the off-diagonal unordered pairs of vertices). The
BKAR forest interpolation formula states that for every function
`ρ : (Edge V → ℝ) → ℝ` smooth (`C^∞`) on the edge-coupling space,

> `ρ(1,…,1) = Σ_F ∫_{[0,1]^{E(F)}} ∂_{E(F)} ρ (x^F(u)) du ,`

where the sum runs over all **forests** `F` on `V` — the acyclic subsets
`E(F)` of the edge set of the complete graph, including the empty forest,
whose term is `ρ(0,…,0)` — and:

- `∂_{E(F)}` is the mixed partial derivative in the edge variables of `F`
  (one differentiation per edge of the forest);
- `x^F(u) ∈ [0,1]^{Edge V}` is the **path-minimum interpolation point**: its
  coordinate at an edge `{i, j}` is the minimum of the parameters `u_e` over
  the edges `e` of the unique path in `F` joining `i` to `j` when `i` and `j`
  lie in the same component of `F`, and `0` when they lie in different
  components. (In particular the coordinate at an edge `e ∈ E(F)` is `u_e`
  itself.)

The formula is the standard interpolation device of constructive field
theory and cluster expansions:

- D. Brydges, T. Kennedy, *Mayer expansions and the Hamilton–Jacobi
  equation*, J. Statist. Phys. **48** (1987) 19–49,
  [doi:10.1007/BF01010398](https://doi.org/10.1007/BF01010398).
- A. Abdesselam, V. Rivasseau, *Trees, forests and jungles: a botanical
  garden for cluster expansions*, in Constructive Physics (Palaiseau 1994),
  Lecture Notes in Physics **446**, Springer, 1995,
  [doi:10.1007/3-540-59190-7_20](https://doi.org/10.1007/3-540-59190-7_20),
  [arXiv:hep-th/9409094](https://arxiv.org/abs/hep-th/9409094).

Repository statistics (all measured on this tree):

- **55 Lean source files** in the library (54 modules under `BKAR/` plus the
  root facade `BKAR.lean`), **18,245 lines**; the Mathlib-only comparator
  audit in `Audit/` adds 3 files, 513 lines.
- **No `sorry`** in the library. The single intentional statement-level
  `sorry` in the repository is the theorem body of the comparator challenge
  `Audit/ForestFormula/Challenge.lean`, filled by
  `Audit/ForestFormula/Solution.lean` (see below).
- **No custom `axiom`**, and no `set_option` other than one linter silence (`warn.classDefReducibility`, in `BKAR/CubePartition/SimplexSector/Singleton.lean`). `#print axioms` on the
  flagship theorem and on the comparator endpoint reports exactly mathlib's
  three standard foundational axioms —
  `[propext, Classical.choice, Quot.sound]`.
- Pinned to Lean `v4.33.0` and `mathlib` `v4.33.0`.

## Main result

The flagship theorem is `BKAR.bkar_formula_forestIndex_cube_contributions`
in [`BKAR/Formula.lean`](BKAR/Formula.lean):

```lean
theorem bkar_formula_forestIndex_cube_contributions
    (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    ρ oneConfig =
      Finset.sum (Finset.univ : Finset (ForestIndex V))
        (fun I => I.cubeContribution ρ)
```

The vocabulary (`V` is any `Fintype` with `DecidableEq`):

- `Edge V` ([`BKAR/Forest.lean`](BKAR/Forest.lean)) — the off-diagonal
  unordered pairs `{ e : Sym2 V // ¬ e.IsDiag }`, i.e. the edges of the
  complete graph on `V`; `oneConfig`/`zeroConfig` are the constant coupling
  configurations `1` and `0`.
- `ForestIndex V` ([`BKAR/Forest.lean`](BKAR/Forest.lean)) — the index of the
  forest sum: a `Finset (Edge V)` bundled with a proof of the acyclicity
  predicate `IsAcyclicEdgeSet` (proved equivalent to Mathlib's
  `SimpleGraph.IsAcyclic` for the generated graph in
  [`BKAR/ForestGraph.lean`](BKAR/ForestGraph.lean)).
- `mixedPartial` ([`BKAR/PartialDeriv.lean`](BKAR/PartialDeriv.lean)) — the
  iterated one-dimensional partial derivative along an enumeration of the
  forest's edge set; under the smoothness hypothesis it is independent of the
  enumeration order
  ([`BKAR/PartialDerivSymmetry.lean`](BKAR/PartialDerivSymmetry.lean)).
- `ForestIndex.cubeContribution`
  ([`BKAR/OrderedAssembly/ForestIndexCube.lean`](BKAR/OrderedAssembly/ForestIndexCube.lean))
  — the term `∫_{[0,1]^{E(F)}} ∂_{E(F)} ρ (x^F(u)) du` of a forest index: the
  Bochner set integral over the unit cube `[0,1]^{E(F)}` of the mixed partial
  at the path-minimum interpolation point `standardInterp`
  ([`BKAR/Interpolation.lean`](BKAR/Interpolation.lean)), realized through a
  canonical forest representative of the edge set — with the realization
  proved immaterial (`cubeContribution_eq_canonicalGrownForestForSupport`).
- `BKARContDiff ρ` ([`BKAR/Smoothness.lean`](BKAR/Smoothness.lean)) — the
  smoothness hypothesis, defined as `ContDiff ℝ (∞ : WithTop ℕ∞) ρ` (that
  is, `C^∞`; deliberately `∞` and not the analytic top `ω` of Mathlib's
  smoothness scale).

**On the smoothness hypothesis.** The classical BKAR formula requires only
`C^{|V|−1}` regularity of `ρ` (a forest on `V` has at most `|V|−1` edges, so
at most `|V|−1` derivatives are ever taken). The formalization assumes `C^∞`
(`BKARContDiff = ContDiff ℝ (∞ : WithTop ℕ∞)`). This is a deliberate
strengthening of the hypothesis, made to streamline the analytic side
conditions of the induction; the statement proved is correspondingly weaker
than the sharpest classical form, and no claim is made at finite
regularity.

**Variants.** [`BKAR/Formula.lean`](BKAR/Formula.lean) also exposes the
identity in its ordered/sector forms: the support/order sector form
(`bkar_formula`), the grown-forest sector and cube-sector forms
(`bkar_formula_grown_forests`,
`bkar_formula_grown_forest_cube_sectors`), proved independence of the
auxiliary forest-extension choices
(`grownForestCubeSectorSum_choice_independent`), and the form with the
empty-forest term split off as `ρ zeroConfig` (`bkar_formula_nonempty`).
The `BKAR/Threshold*.lean` files develop a threshold / layer-cake API for
the interpolation point: threshold connectivity in the forest is equivalent
to the path-minimum inequality, the threshold-connected vertices form a
finite partition at each level, and the interpolation value is recovered as
a layer-cake sum of threshold-component indicators.

## Verified against a Mathlib-only statement

So that the main claim can be checked without reading the 18k-line
development, it is restated **using only Mathlib** — no project definitions —
in [`Audit/ForestFormula/Challenge.lean`](Audit/ForestFormula/Challenge.lean),
in the format of
[`leanprover/comparator`](https://github.com/leanprover/comparator). The
challenge builds its own mirror vocabulary from Mathlib primitives: forests
via `SimpleGraph.IsAcyclic` of the graph generated by the edge set, the
interpolation point in the choice-free threshold form — the `sSup` of the
thresholds `s ∈ [0,1]` at which the endpoints of the edge remain connected
using only couplings `≥ s` — the mixed partial as an iterated
one-dimensional `deriv`, and the term of each forest as a Bochner set
integral over the unit cube. The challenge statement is:

```lean
/-- **Challenge statement** (Mathlib-only): the BKAR forest interpolation formula. -/
theorem bkar_formula_forestIndex_cube_contributions (ρ : (Edge V → ℝ) → ℝ)
    (hρ : ContDiffHyp ρ) :
    ρ (fun _ => 1) = ∑ J : ForestIndex V, cubeContribution J ρ := by
  sorry
```

(`ContDiffHyp` mirrors `BKARContDiff = ContDiff ℝ (∞ : WithTop ℕ∞)`; the
`sorry` is the
challenge's intentional placeholder — the only `sorry` in the repository.)
[`Audit/ForestFormula/Solution.lean`](Audit/ForestFormula/Solution.lean)
proves the **character-for-character identical statement** (only the proof
differs) from the repository flagship through explicit bridge lemmas, and
`#print axioms` on the proved endpoint
`BKARMirror.bkar_formula_forestIndex_cube_contributions` reports exactly
`[propext, Classical.choice, Quot.sound]`. The comparator configuration is
[`Audit/ForestFormula/comparator.json`](Audit/ForestFormula/comparator.json),
and the comparator has been executed against it
(`lake env comparator Audit/ForestFormula/comparator.json`): it exports both
modules, confirms the challenge and solution statements agree, checks the
axiom allowlist, and the Lean kernel accepts the solution.

## Building

The project uses [`elan`](https://github.com/leanprover/elan) (the Lean
toolchain manager) and Lake. The toolchain is pinned in
[`lean-toolchain`](lean-toolchain), so `elan` installs the right Lean version
automatically.

```bash
# from the repository root
lake exe cache get      # download prebuilt mathlib oleans (avoids a multi-hour mathlib build)
lake build              # the library (default target BKAR: 2,751 build jobs)
lake build BKAR Audit   # library + comparator surface (8,763 build jobs)
```

`lake exe cache get` requires the committed
[`lake-manifest.json`](lake-manifest.json), which pins the exact dependency
revisions. All files are elaborated with strict options (`autoImplicit`
off, unused-variable/simp linters on). To use the library, `import BKAR`
(the root facade [`BKAR.lean`](BKAR.lean)) pulls in the whole development;
the main theorems are in `import BKAR.Formula`.

## Repository layout

```
BKAR/
  Forest.lean, ForestGraph.lean    forests: acyclic edge sets, the path API,
                                   bridge to Mathlib SimpleGraph acyclicity
  Interpolation.lean               configurations and the path-minimum
                                   interpolation point x^F(u)
  PartialDeriv.lean,
  PartialDerivSymmetry.lean        iterated mixed partials; order-independence
  Smoothness.lean                  the C^∞ hypothesis BKARContDiff
  Differential.lean                active edges and one-edge forest extensions
  Ordered*.lean                    the ordered expansion: one-edge FTC step,
                                   branches, recursion, terminal growths
  CubePartition/                   ordered simplex sectors and their a.e.
                                   partition of the unit cube; set integrals
  OrderedAssembly/                 assembly into the forest-index sum;
                                   ForestIndexCube.lean defines cubeContribution
  Threshold.lean,
  ThresholdComponents.lean,
  ThresholdLayerCake.lean          threshold / layer-cake API for x^F(u)
  Formula.lean                     the flagship theorem and public variants
BKAR.lean                          root facade (imports the whole development)
Audit/ForestFormula/               Mathlib-only comparator challenge, solution,
                                   and comparator.json
```

## How this was built

The original Lean development was written by GPT-5.5 and Claude Opus
4.6–4.8, under the close supervision of the author. The extraction into this
standalone repository, the Mathlib-only comparator, and the publication
packaging were done by Claude Fable 5, under the same supervision. The
models, tooling, cost, and review status are disclosed in full in
[`formalization.yaml`](formalization.yaml), following the
[mathlib-initiative](https://github.com/mathlib-initiative/formalization.yaml)
standard.

This formalization is built on [Lean 4](https://lean-lang.org) and
[Mathlib](https://github.com/leanprover-community/mathlib4).

## Author and citation

The Lean development is by **Scott Armstrong**. If you use this
formalization, please cite it using the metadata in
[`CITATION.cff`](CITATION.cff).

## Acknowledgements

The author was supported by the European Research Council (ERC) under the
European Union's Horizon Europe research and innovation programme, grant
agreement No. 101200828.

This formalization is built on [Lean 4](https://lean-lang.org) and
[Mathlib](https://github.com/leanprover-community/mathlib4); the comparator
audit in [`Audit/`](Audit/) uses
[`leanprover/comparator`](https://github.com/leanprover/comparator).

## License

The code in this repository is licensed under the **Apache License 2.0**
(see [`LICENSE`](LICENSE)).
