import BKAR.OrderedAssembly.LocalRecursion
import BKAR.OrderedAssembly.AllBranches
import BKAR.OrderedAssembly.AllBranchesRegrouping
import BKAR.OrderedAssembly.AllBranchesTelescoping
import BKAR.OrderedAssembly.AllBranchesFibers
import BKAR.OrderedAssembly.AllBranchesFiberBridge
import BKAR.OrderedAssembly.CanonicalForestBridge
import BKAR.OrderedAssembly.ChosenGrowth
import BKAR.OrderedAssembly.CanonicalSector
import BKAR.OrderedAssembly.CubeFold
import BKAR.OrderedAssembly.ForestIndexCube
import BKAR.OrderedAssembly.AllBranchesFiberSmoothness
import BKAR.OrderedAssembly.AllBranchesSmoothness

/-! # Ordered assembly layer (facade)

Re-exports the assembly of the ordered recursion into the final formula:
the all-branches expansion and its telescoping, regrouping by support and
order, the fiber analysis of the boundary tree sum, canonical forests
realizing each support, sectorwise canonicalization, and the fold into one
cube contribution per forest index.
-/
