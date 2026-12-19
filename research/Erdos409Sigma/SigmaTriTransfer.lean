import SigmaTriSelect
import SigmaTriJacobian

/-! Specializing the budget to rational samples estimates the gain on almost all rows. -/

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

lemma enough
    (g : ∀ᶠ n in u,∀ i,Cell (M n) (x n i) (a n i) (y n i) (b n i))
    (sp : ∀ᶠ n in u,∀ j,0 < s n j)
    (bnd : Budget u T (charts (Z u s) (Z u x) (Z u a)) (volume (Z u x) (Z u a))) :
    ∀ᶠ n in u,profit (∏ j,s n j) (y n) ≤ charge ℚ ℚ + 1/2*T n := by
  have e : ∀ᶠ n in u,∀ c j,view (s n) (x n) (a n) c j =
      (charts (Z u s) (Z u x) (Z u a) c j).rep n := by
    refine eventually_all.mpr fun c => eventually_all.mpr fun j => mk_eq_iff.mp ?_
    rcases j with j|j
    · rfl
    exact (transport_point (u:=u) (φ:=RingHom.id (U u))
      (s:=fun i => (x i j:ℚ)) (t:=fun i => (a i j:ℚ))
      (x:=Z u x j) (a:=Z u a j) rfl rfl (c j)).symm
  have f : ∀ᶠ n in u,∀ c,weights (x n) (a n) c=(volume (Z u x) (Z u a) c).rep n := by
    refine eventually_all.mpr fun c => mk_eq_iff.mp ?_
    exact (transport_volume (u:=u) (φ:=RingHom.id (U u)) (x:=Z u x) (a:=Z u a)
      (s:=x) (t:=a) (fun _ => rfl) (fun _ => rfl) c).symm
  filter_upwards [g,sp,e,f,bnd (1/2) (by norm_num)] with n h p v w r
  refine lower h p _ fun sel => ?_
  have j := r sel
  simp only [←v,←w] at j
  exact j

#print axioms enough
end
end SigmaTri
