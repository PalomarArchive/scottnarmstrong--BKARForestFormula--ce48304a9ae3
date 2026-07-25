import BKAR.OrderedAssembly.CubeFold

section TypeclassCache

variable (V : Type*) [Fintype V] [DecidableEq V]

private instance : Fintype V := inferInstance
private instance : DecidableEq V := inferInstance

end TypeclassCache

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
