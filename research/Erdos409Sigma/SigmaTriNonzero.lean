import SigmaTriTransfer

/-! The prime conditions keep all columns and all their local gain factors nonzero. -/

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
variable {u : Ultrafilter ℕ} {T : ℕ → ℝ}
open IntermediateField
variable {I H : Type} [Fintype I] [Fintype H]
variable {s : ℕ → H → ℕ} {x a y b : ℕ → I → ℕ} {M : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {V : ℕ → ℕ} {l : Tendsto V u atTop}

omit [Fintype I] in
lemma regular (g : ∀ᶠ n in u,∀ i,Cell (M n) (x n i) (a n i) (y n i) (b n i)) (i : I) (j : Chart) :
    point (Z u x i) (Z u a i) j ≠ 0 ∧ factor (Z u x i) (Z u a i) j ≠ 0 := by
  have p := transport_point (u:=u) (φ:=RingHom.id (U u))
    (s:=fun n => (x n i:ℚ)) (t:=fun n => (a n i:ℚ))
    (x:=Z u x i) (a:=Z u a i) rfl rfl j
  have q := transport_factor (u:=u) (φ:=RingHom.id (U u))
    (s:=fun n => (x n i:ℚ)) (t:=fun n => (a n i:ℚ))
    (x:=Z u x i) (a:=Z u a i) rfl rfl j
  simp only [RingHom.id_apply] at p q
  rw [p,q]
  exact ⟨mk_ne_zero.mpr (g.mono fun _ t => (t i).point_ne j),
    mk_ne_zero.mpr (g.mono fun _ t => (t i).factor_ne j)⟩

#print axioms regular
end
end SigmaTri
