import SigmaTriSelected

/-! Six integer generators, including the initial state, suffice for a field closed under all marked prime transitions. -/

namespace SigmaTri
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Finset SigmaRank
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a y b : ℕ → Step → ℕ}
variable {L : ℕ → ℕ} {T : Set (U u)}
open SigmaTables (constantField constants)
open SigmaBracketBound (base_iff finite_mem)
open SigmaTables (Broad plain coords)
open SigmaLookup (Small lookup read_mk)
open SigmaPaint (Sparse)
variable {J : Type} {c : ℕ → J} {f : ℕ → Slot → ℕ} {t : ℕ → Sample}
variable {e : Samples u v V f T t}
open SigmaGenericPair (variableAt)
variable {Q A₀ Y B : I → ℕ → ℕ}

abbrev field (l : Tendsto V u atTop) (T : Set (U u)) := (adjoin (constants l) T).acl

theorem Series.saturated (l : Tendsto V u atTop) (h : Series u V L r Q A₀ Y B) :
    ∃ T : Set (U u),T.Finite ∧ T ⊆ insert (variableAt u r) (Set.range (val u Q)) ∧
      variableAt u r∈T ∧ T.ncard ≤ 6 ∧
      ∀ j,source u Q A₀ j∈field l T → val u Q j∈field l T := by
  by_contra z
  push Not at z
  obtain ⟨g,hg⟩ := chooseSix (K:=constants l) (r:=variableAt u r)
    (q:=val u Q) (X:=source u Q A₀) z
  exact h.fresh l g hg

lemma Series.root (h : Series u V L r Q A₀ Y B) (j) : val u Q j ≠ 0 :=
  mk_ne_zero.mpr ((h.cell j).mono fun _ w => Nat.cast_ne_zero.mpr w.px.ne_zero)

lemma Series.both (l : Tendsto V u atTop) (h : Series u V L r Q A₀ Y B)
    {T : Set (U u)} {j : I} (w : source u Q A₀ j∈field l T) (e : val u Q j∈field l T) :
    val u A₀ j ∈ field l T := by
  rw [←mul_div_cancel_right₀ (val u A₀ j) (pow_ne_zero 2 (h.root j))]
  exact (field l T).div_mem w (by rw [pow_two]; exact (field l T).mul_mem e e)

#print axioms Series.saturated
#print axioms Series.root
#print axioms Series.both
end
end SigmaTri
