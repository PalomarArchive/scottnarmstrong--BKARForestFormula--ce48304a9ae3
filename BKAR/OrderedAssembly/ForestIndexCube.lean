import BKAR.OrderedAssembly.CubeFold

/-! # The cube contribution of a forest index

Defines `ForestIndex.cubeContribution`, the ordinary cube contribution
attached to an abstract forest index — the integral over `[0,1]^{E(F)}` of
the forest mixed partial at the interpolated point — realized through a
canonical reached forest and independent of the active-extension choice
system used to realize it.  This is the right-hand side of the flagship
form of the BKAR forest interpolation formula (see `BKAR.Formula`).
-/

noncomputable section

namespace BKAR

namespace ForestIndex

variable {V : Type*} [Fintype V] [DecidableEq V]

/--
The ordinary cube contribution attached to an abstract forest index.

The value is independent of the active-extension choice system used to realize
the support as a rich forest; if no such system is available, this definition
uses `0` as a harmless fallback. The public BKAR theorem will remove that
fallback by constructing a global choice system.
-/
def cubeContribution (I : ForestIndex V) (ρ : (Edge V → ℝ) → ℝ) : ℝ :=
  by
    classical
    exact
      if hchoices : Nonempty (Forest.ActiveExtensionChoice V) then
        (Forest.canonicalReachedForestForSupport (Classical.choice hchoices) I)
          |>.cubeContribution ρ
      else
        0

/--
Any concrete active-extension choice system realizes the same abstract
forest-index cube contribution.
-/
theorem cubeContribution_eq_canonicalReachedForestForSupport
    (I : ForestIndex V) (choices : Forest.ActiveExtensionChoice V)
    (ρ : (Edge V → ℝ) → ℝ) (hρ : BKARContDiff ρ) :
    I.cubeContribution ρ =
      (Forest.canonicalReachedForestForSupport choices I).cubeContribution ρ := by
  classical
  unfold cubeContribution
  rw [dif_pos ⟨choices⟩]
  exact
    Forest.canonicalReachedForestForSupport_cubeContribution_eq_of_choices
      (Classical.choice ⟨choices⟩) choices I ρ hρ

end ForestIndex

end BKAR
