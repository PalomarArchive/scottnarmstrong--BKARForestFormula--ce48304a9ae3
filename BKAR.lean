import BKAR.CubePartition
import BKAR.CubePartition.Branches
import BKAR.CubePartition.CubeIntegral
import BKAR.CubePartition.MeasurePartition
import BKAR.CubePartition.MeasureSmoothness
import BKAR.CubePartition.Orders
import BKAR.CubePartition.Prefixed
import BKAR.CubePartition.SimplexSector
import BKAR.CubePartition.SimplexSector.Equiv
import BKAR.CubePartition.SimplexSector.Finite
import BKAR.CubePartition.SimplexSector.Pair
import BKAR.CubePartition.SimplexSector.Singleton
import BKAR.CubePartition.Smoothness
import BKAR.CubePartition.Support
import BKAR.CubePartition.Support.Contribution
import BKAR.CubePartition.Support.Growth
import BKAR.CubePartition.Support.Terminal
import BKAR.Differential
import BKAR.Forest
import BKAR.ForestGraph
import BKAR.Formula
import BKAR.Interpolation
import BKAR.OrderedAssembly
import BKAR.OrderedAssembly.AllBranches
import BKAR.OrderedAssembly.AllBranchesFiberBridge
import BKAR.OrderedAssembly.AllBranchesFiberBridge.Core
import BKAR.OrderedAssembly.AllBranchesFiberBridge.FollowOrder
import BKAR.OrderedAssembly.AllBranchesFiberBridge.LowRank
import BKAR.OrderedAssembly.AllBranchesFibers
import BKAR.OrderedAssembly.AllBranchesFiberSmoothness
import BKAR.OrderedAssembly.AllBranchesRegrouping
import BKAR.OrderedAssembly.AllBranchesSmoothness
import BKAR.OrderedAssembly.AllBranchesTelescoping
import BKAR.OrderedAssembly.CanonicalForestBridge
import BKAR.OrderedAssembly.CanonicalSector
import BKAR.OrderedAssembly.ChosenGrowth
import BKAR.OrderedAssembly.CubeFold
import BKAR.OrderedAssembly.ForestIndexCube
import BKAR.OrderedAssembly.LocalRecursion
import BKAR.OrderedBranch
import BKAR.OrderedExpansion
import BKAR.OrderedForest
import BKAR.OrderedTerminalGrowth
import BKAR.OrderedParams
import BKAR.OrderedRecursion
import BKAR.OrderedRemainder
import BKAR.OrderedSimplex
import BKAR.OrderedTerminal
import BKAR.PartialDeriv
import BKAR.PartialDerivSymmetry
import BKAR.Smoothness
import BKAR.Threshold
import BKAR.ThresholdComponents
import BKAR.ThresholdLayerCake

/-! # The Brydges–Kennedy–Abdesselam–Rivasseau forest interpolation formula

Root facade: importing this module brings in the whole development.

For a finite vertex set `V` and a function `ρ : (Edge V → ℝ) → ℝ` smooth
(`C^∞`) on the edge-coupling space (`BKARContDiff`), the BKAR forest
interpolation formula states

  `ρ(1,…,1) = ∑_{forests F} ∫_{[0,1]^{E(F)}} ∂_{E(F)} ρ (x^F(u)) du`,

summing over all acyclic edge subsets of the complete graph on `V` (the
empty forest contributing `ρ(0,…,0)`), where `∂_{E(F)}` is the mixed
partial derivative in the edge variables of `F` and `x^F(u)` is the
path-minimum interpolation: the coordinate of `x^F(u)` at an edge `{i, j}`
is the minimum of `u` along the unique forest path joining `i` to `j`, and
`0` when `i` and `j` lie in different components of `F`.

The flagship formal statement is
`BKAR.bkar_formula_forestIndex_cube_contributions` in `BKAR.Formula`, with
sector-form and empty-forest-split variants alongside, and a threshold /
layer-cake API for the interpolation points in the `BKAR.Threshold` files.

The formalization assumes `ρ` is `C^∞` (`BKARContDiff = ContDiff ℝ ⊤`)
where the classical statement needs only `C^{|V|-1}`; this is a deliberate
strengthening of the hypothesis.

## References

* D. Brydges, T. Kennedy, *Mayer expansions and the Hamilton–Jacobi
  equation*, J. Statist. Phys. 48 (1987) 19–49.
* A. Abdesselam, V. Rivasseau, *Trees, forests and jungles: a botanical
  garden for cluster expansions*, in Constructive Physics (Palaiseau 1994),
  Lecture Notes in Physics 446, Springer, 1995.  arXiv:hep-th/9409094.
-/
