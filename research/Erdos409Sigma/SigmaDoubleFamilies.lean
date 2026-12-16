import SigmaDoubleLift

/-! Transfer the finite product of the chart menus and determinants. -/

namespace SigmaDouble
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open ArithmeticJacobian SigmaSum
open SigmaUltralog (Z)
open SigmaSaving (rat)
variable {u : Ultrafilter ℕ} {F A I J : Type} [Field F] [Fintype A] [Fintype I]
variable {M N : ℕ → ℕ} {a q w b r : ℕ → I → ℕ} {s : ℕ → A → ℕ}
variable {x y z : ℕ → I → ℚ} {H : ℕ → ℝ} {l : Tendsto N u atTop}

def menu (s : A → F) (a q w b r x y : I → F) :=
  join s (fun i => row (a i) (q i) (w i) (b i) (r i) (x i) (y i))

def density (M : F) (s : A → F) (a q w b r x y z : I → F) :=
  volume s (fun i t => jaclog M (a i) (q i) (w i) (b i) (r i) (x i) (y i) (z i) t)

abbrev menuAt (s : ℕ → A → ℕ) (a q w b r : ℕ → I → ℕ) (x y : ℕ → I → ℚ) (n : ℕ) :=
  menu (rat (s n)) (rat (a n)) (rat (q n)) (rat (w n)) (rat (b n)) (rat (r n)) (x n) (y n)

abbrev densityAt (M : ℕ → ℕ) (s : ℕ → A → ℕ) (a q w b r : ℕ → I → ℕ)
    (x y z : ℕ → I → ℚ) (n : ℕ) :=
  density (M n:ℚ) (rat (s n)) (rat (a n)) (rat (q n)) (rat (w n)) (rat (b n)) (rat (r n))
    (x n) (y n) (z n)

omit [Fintype A] [Fintype I] in
lemma liftmenu (t : I → Mode) (j : Columns A I) :
    menu (Z u s) (Z u a) (Z u q) (Z u w) (Z u b) (Z u r) (lift u x) (lift u y) t j =
      liftQ u (fun n => menuAt s a q w b r x y n t j) := by
  rcases j with j|⟨i,j⟩
  · rfl
  exact liftrow (u:=u) (fun n => (a n i:ℚ)) (fun n => (q n i:ℚ)) (fun n => (w n i:ℚ))
    (fun n => (b n i:ℚ)) (fun n => (r n i:ℚ)) (fun n => x n i) (fun n => y n i) (t i) j

lemma liftdensity (t : I → Mode) :
    density (variableAt u M) (Z u s) (Z u a) (Z u q) (Z u w) (Z u b) (Z u r)
      (lift u x) (lift u y) (lift u z) t =
      liftQ u (fun n => densityAt M s a q w b r x y z n t) := by
  unfold density
  simp only [Z,SigmaUltralog.N,variableAt,lift,liftjac]
  exact liftvol (u:=u) (fun n => rat (s n)) (fun n i =>
    jaclog (M n:ℚ) (a n i) (q n i) (w n i) (b n i) (r n i) (x n i) (y n i) (z n i)) t

#print axioms liftmenu
#print axioms liftdensity
end
end SigmaDouble
