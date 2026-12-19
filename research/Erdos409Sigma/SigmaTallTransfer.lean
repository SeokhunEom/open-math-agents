import SigmaTallSelect
import SigmaTallDeterminant
import SigmaFourthAxisAll

/-! Each chart stays in the algebraic hull, and the estimates pass to all samples in an ultrafilter set. -/

namespace SigmaTall
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cubic slope disc nextVal vanish common simple invariant invariant_pos invariant_size
  cast_cubic cast_slope cast_cross cast_next ord_strict unit_of unit_nat fee_bound ld at_fixed next_diff
  ld_div ld_pow diff_cubic diff_disc profit ord_prod select_bound)
open Finset
variable {width : ℕ}

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
variable {u : Ultrafilter ℕ} {T : ℕ → ℝ}
open IntermediateField
variable {I H : Type} [Fintype I] [Fintype H]
variable {s : ℕ → H → ℕ} {x a y b : ℕ → I → ℕ} {M : ℕ → ℕ}

lemma enough
    (g : ∀ᶠ n in u,∀ i,Cell width (M n) (x n i) (a n i) (y n i) (b n i))
    (sp : ∀ᶠ n in u,∀ j,0 < s n j)
    (bnd : Budget u T (charts (width:=width) (Z u s) (Z u x) (Z u a)) (volume (Z u x) (Z u a))) :
    ∀ᶠ n in u,profit (∏ j,s n j) (y n) ≤ charge ℚ ℚ + 1/2*T n := by
  have e : ∀ᶠ n in u,∀ (c : I → Chart width) j,view (s n) (x n) (a n) c j =
      (charts (width:=width) (Z u s) (Z u x) (Z u a) c j).rep n := by
    refine eventually_all.mpr fun c => eventually_all.mpr fun j => mk_eq_iff.mp ?_
    rcases j with j|j
    · rfl
    exact (transport_point (u:=u) (φ:=RingHom.id (U u))
      (s:=fun i => (x i j:ℚ)) (t:=fun i => (a i j:ℚ))
      (x:=Z u x j) (a:=Z u a j) rfl rfl (c j)).symm
  have f : ∀ᶠ n in u,∀ (c : I → Chart width),weights (x n) (a n) c=(volume (Z u x) (Z u a) c).rep n := by
    refine eventually_all.mpr fun c => mk_eq_iff.mp ?_
    exact (transport_volume (u:=u) (φ:=RingHom.id (U u)) (x:=Z u x) (a:=Z u a)
      (s:=x) (t:=a) (fun _ => rfl) (fun _ => rfl) c).symm
  filter_upwards [g,sp,e,f,bnd (1/2) (by norm_num)] with n h p v w r
  refine lower h p _ fun sel => ?_
  have j := r sel
  simp only [←v,←w] at j
  exact j
end

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
variable {u : Ultrafilter ℕ} {T : ℕ → ℝ}
open IntermediateField
variable {I H : Type} [Fintype I] [Fintype H]
variable {s : ℕ → H → ℕ} {x a y b : ℕ → I → ℕ} {M : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {V : ℕ → ℕ} {l : Tendsto V u atTop}

omit [Fintype I] in
lemma regular (g : ∀ᶠ n in u,∀ i,Cell width (M n) (x n i) (a n i) (y n i) (b n i)) (i : I) (j : Chart width) :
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
end

lemma contains {E : Type} [Field E] [CharZero E] {A : IntermediateField ℚ E}
    {x a : E} (hx : x∈A) (ha : a∈A) (j : Chart width) : point x a j∈A := by
  cases j with
  | base => exact hx
  | other => exact ha
  | next =>
    unfold point SigmaRank.nextVal
    exact add_mem (add_mem (mul_mem ha (add_mem (add_mem (pow_mem hx _) hx) (one_mem _)))
      (pow_mem hx _)) hx
  | critical i j =>
    have t : a*x^2∈A := mul_mem ha (pow_mem hx _)
    unfold point SigmaRank.cubic SigmaRank.disc
    apply div_mem <;> apply pow_mem
    · exact add_mem (add_mem (add_mem (mul_mem (ofNat_mem _ _) (pow_mem hx _))
        (mul_mem (ofNat_mem _ _) (pow_mem hx _))) (mul_mem (ofNat_mem _ _) hx)) (ofNat_mem _ _)
    exact sub_mem (add_mem (sub_mem (mul_mem (ofNat_mem _ _) (pow_mem t _))
      (mul_mem (ofNat_mem _ _) (pow_mem t _))) (mul_mem (ofNat_mem _ _) t)) (ofNat_mem _ _)

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
variable {u : Ultrafilter ℕ} {T : ℕ → ℝ}
open IntermediateField
variable {I H : Type} [Fintype I] [Fintype H]
variable {s : ℕ → H → ℕ} {x a y b : ℕ → I → ℕ} {M : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {V : ℕ → ℕ} {l : Tendsto V u atTop}

omit [Fintype H] [Fintype I] in
lemma inside {F : Type} [Field F] [CharZero F] {r : H → F} {z v : I → F}
    (h : ∀ i,v i∈Hull (Sum.elim r z)) (c : I → Chart width) (j : H ⊕ I) :
    charts r z v c j∈Hull (Sum.elim r z) := by
  let E := Hull (Sum.elim r z)
  rcases j with j|i
  · exact axis (Sum.elim r z) (.inl j)
  have zz : z i∈E := axis (Sum.elim r z) (.inr i)
  have aa : v i∈E := h i
  exact contains zz aa (c i)
end

#print axioms enough
#print axioms regular
#print axioms inside
end
end SigmaTall
