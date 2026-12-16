import SigmaCofactorForward

/-! Use one polynomial list for the first three positions. -/

namespace SigmaCofactor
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
open SigmaGenericPair (pair atPoint column evaluate)
open SigmaLookup (Short Small)
open SigmaLong (eqn eqn_bi)
open SigmaAtlas (Bidegree)
open SigmaRigidPaths (OnAny)
open Polynomial
variable {u : Ultrafilter ℕ} {N q a : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {c : ℕ → J} {h k m n : ℕ}
open SigmaTables (Broad atIndex input)
open SigmaSieve (Chain)
open SigmaOrbit (boundedHeight)
variable {A Q : ℕ → ℕ → ℕ} {j : ℕ}

lemma triple_list (h : ∀ j≤2,Marked u N (atIndex Q j) (atIndex A j) (k*2)) :
    ∃ (n : ℕ) (D : ℕ → Finset (Polynomial (ℤ[X]))),
      (∀ᶠ m in atTop,(D m).card^k ≤ m) ∧ (∀ m,∀ P∈D m,Bidegree n P) ∧
      ∀ᶠ i in u,∀ j≤2,OnAny (D (N i)) (Q i j) (A i j) := by
  unfold Marked at h
  choose d V p b e using fun i : Fin 3 => h i.val (by omega)
  let D := fun m => univ.biUnion fun i => V i m
  refine ⟨univ.sup d,D,?_,?_,?_⟩
  · filter_upwards [eventually_all.mpr p,eventually_ge_atTop (3^(k*2))] with m hm a
    obtain ⟨j,_,r⟩ := univ.exists_max_image (fun i => (V i m).card) univ_nonempty
    have c : (D m).card ≤ 3*(V j m).card :=
      (card_biUnion_le_card_mul _ _ _ r).trans (by rw [card_univ,Fintype.card_fin])
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Nat.zero_le _)
    rw [←pow_mul]
    apply (Nat.pow_le_pow_left c _).trans
    rw [mul_pow,pow_two m]
    exact Nat.mul_le_mul a (hm j)
  · intro m P hp
    obtain ⟨j,hj,r⟩ := mem_biUnion.mp hp
    have v := b j m _ r
    exact ⟨v.1,v.2.1.trans_le (le_sup hj),fun i => (v.2.2 i).trans_le (le_sup hj)⟩
  filter_upwards [eventually_all.mpr e] with i s
  intro j a
  obtain ⟨P,u,t⟩ := s ⟨j,by omega⟩
  exact ⟨P,mem_biUnion.mpr ⟨_,mem_univ _,u⟩,t⟩

#print axioms triple_list
end
end SigmaCofactor
