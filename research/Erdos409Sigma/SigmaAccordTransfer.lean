import SigmaAccordDeterminant

/-! Each chart stays in the algebraic hull, and the estimates pass to all samples in an ultrafilter set. -/

namespace SigmaAccord
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open Finset
variable {width : ℕ}

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
variable {u : Ultrafilter ℕ} {T : ℕ → ℝ}
open IntermediateField
variable {I H : Type} [Fintype I] [Fintype H]
variable {s : ℕ → H → ℕ} {x a p y b : ℕ → I → ℕ} {M : ℕ → ℕ}

lemma enough
    (g : ∀ᶠ n in u,∀ i,Row width (M n) (x n i) (a n i) (p n i) (y n i) (b n i))
    (sp : ∀ᶠ n in u,∀ j,0 < s n j)
    (bnd : Budget u T (charts (width:=width) (Z u s) (Z u x) (Z u a) (Z u p)) (volume (Z u x) (Z u a) (Z u p))) :
    ∀ᶠ n in u,profit (∏ j,s n j) (y n) ≤ charge ℚ ℚ + 1/2*T n := by
  have e : ∀ᶠ n in u,∀ (c : I → Chart width) j,view (s n) (x n) (a n) (p n) c j =
      (charts (width:=width) (Z u s) (Z u x) (Z u a) (Z u p) c j).rep n := by
    refine eventually_all.mpr fun c => eventually_all.mpr fun j => mk_eq_iff.mp ?_
    rcases j with j|j
    · rfl
    exact (transport_point (u:=u) (φ:=RingHom.id (U u))
      (s:=fun i => (x i j:ℚ)) (t:=fun i => (a i j:ℚ)) (f:=fun i => (p i j:ℚ))
      (x:=Z u x j) (a:=Z u a j) (d:=Z u p j) rfl rfl rfl (c j)).symm
  have f : ∀ᶠ n in u,∀ (c : I → Chart width),weights (x n) (a n) (p n) c=(volume (Z u x) (Z u a) (Z u p) c).rep n := by
    refine eventually_all.mpr fun c => mk_eq_iff.mp ?_
    exact (transport_volume (u:=u) (φ:=RingHom.id (U u)) (x:=Z u x) (a:=Z u a) (d:=Z u p)
      (s:=x) (t:=a) (f:=p) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) c).symm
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
variable {s : ℕ → H → ℕ} {x a p y b : ℕ → I → ℕ} {M : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {V : ℕ → ℕ} {l : Tendsto V u atTop}

omit [Fintype I] in
lemma regular (g : ∀ᶠ n in u,∀ i,Row width (M n) (x n i) (a n i) (p n i) (y n i) (b n i)) (i : I) (j : Chart width) :
    point (Z u x i) (Z u a i) (Z u p i) j ≠ 0 ∧ factor (Z u x i) (Z u a i) (Z u p i) j ≠ 0 := by
  have tp := transport_point (u:=u) (φ:=RingHom.id (U u))
    (s:=fun n => (x n i:ℚ)) (t:=fun n => (a n i:ℚ)) (f:=fun n => (p n i:ℚ))
    (x:=Z u x i) (a:=Z u a i) (d:=Z u p i) rfl rfl rfl j
  have q := transport_factor (u:=u) (φ:=RingHom.id (U u))
    (s:=fun n => (x n i:ℚ)) (t:=fun n => (a n i:ℚ)) (f:=fun n => (p n i:ℚ))
    (x:=Z u x i) (a:=Z u a i) (d:=Z u p i) rfl rfl rfl j
  simp only [RingHom.id_apply] at tp q
  rw [tp,q]
  exact ⟨mk_ne_zero.mpr (g.mono fun _ t => (t i).point_ne j),
    mk_ne_zero.mpr (g.mono fun _ t => (t i).factor_ne j)⟩
end

lemma contains {E : Type} [Field E] [CharZero E] {A : IntermediateField ℚ E}
    {x a p : E} (hx : x∈A) (ha : a∈A) (hp : p∈A) (j : Chart width) : point x a p j∈A := by
  cases j with
  | base => exact hx
  | left j => exact SigmaCargo.contains hx (A.div_mem ha hx) hp j
  | right j =>
    rw [point]
    cases j with
    | base => exact hx
    | other => exact ha
    | next =>
      unfold SigmaDuet.point SigmaDuet.out SigmaCargo.G
      repeat' first | assumption | apply sub_mem | apply add_mem | apply mul_mem |
        apply pow_mem | apply one_mem
    | critical z i j =>
      cases z <;> simp only [SigmaDuet.point,SigmaDuet.disc,SigmaDuet.cut,
        SigmaDuet.hinge,ite_true,Bool.false_eq_true,ite_false] <;>
        repeat' first | assumption | apply A.div_mem | apply sub_mem | apply add_mem |
          apply mul_mem | apply pow_mem | apply ofNat_mem | apply one_mem

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
variable {u : Ultrafilter ℕ} {T : ℕ → ℝ}
open IntermediateField
variable {I H : Type} [Fintype I] [Fintype H]
variable {s : ℕ → H → ℕ} {x a p y b : ℕ → I → ℕ} {M : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {V : ℕ → ℕ} {l : Tendsto V u atTop}

omit [Fintype H] [Fintype I] in
lemma inside {F : Type} [Field F] [CharZero F] {r : H → F} {z v t : I → F}
    (h : ∀ i,v i∈Hull (Sum.elim r z)) (k : ∀ i,t i∈Hull (Sum.elim r z)) (c : I → Chart width) (j : H ⊕ I) :
    charts r z v t c j∈Hull (Sum.elim r z) := by
  let E := Hull (Sum.elim r z)
  rcases j with j|i
  · exact axis (Sum.elim r z) (.inl j)
  have zz : z i∈E := axis (Sum.elim r z) (.inr i)
  have aa : v i∈E := h i
  exact contains zz aa (k i) (c i)
end

#print axioms enough
#print axioms regular
#print axioms inside
end
end SigmaAccord
