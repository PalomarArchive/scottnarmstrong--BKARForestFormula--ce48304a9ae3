import BKAR.CubePartition.Support
import BKAR.CubePartition.Prefixed
import BKAR.CubePartition.CubeIntegral
import BKAR.CubePartition.MeasurePartition
import BKAR.CubePartition.MeasureSmoothness
import BKAR.CubePartition.SimplexSector
import BKAR.CubePartition.SimplexSector.Finite

/-! # Cube partition layer (facade)

Re-exports the conversion from the recursion's nested ordered-simplex
integrals to genuine set integrals over the unit cube `[0,1]^{E(F)}`: the
ordered sectors and their almost-everywhere disjoint partition of the cube,
the simplex-sector conversion, and the regrouping of contributions by
support.
-/
