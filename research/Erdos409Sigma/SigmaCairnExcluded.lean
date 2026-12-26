import SigmaCairnAll
import SigmaShaleAll

/-! An unconditional obstruction to finite algebraic capture for every ninth-power sample. -/

namespace SigmaCairn
noncomputable section


theorem guards : SigmaShale.RealGuards := by
  intro u N I t Z W E D l v b s o a h g
  exact universal l v b s o a h g

theorem excluded {u : Ultrafilter ℕ} {x V H K p : ℕ → ℕ}
    (s : SigmaHarbour.Sample u x V H K p) : ¬SigmaDahlia.Capture s.top x p :=
  SigmaShale.obstruction guards s

#print axioms guards
#print axioms excluded

end
end SigmaCairn
