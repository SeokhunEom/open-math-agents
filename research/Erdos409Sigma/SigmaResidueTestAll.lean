import SigmaPrimeResidueAll

/-! In characteristic zero a proper relation ideal cannot be stable under every formal partial derivative. -/

namespace SigmaResidueTest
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
open SigmaPrimeResidue MvPolynomial

variable {I : Type} {F : Type} [Field F] [CharZero F]

lemma degree (p : MvPolynomial I ℚ) (i : I) (h : pderiv i p≠0) :
    (pderiv i p).totalDegree< p.totalDegree := by
  have step : ∀ d∈(pderiv i p).support,Finsupp.degree d+1≤ p.totalDegree := by
    intro d k
    rw [MvPolynomial.mem_support_iff,coeff_pderiv] at k
    have t : d+Finsupp.single i 1∈p.support :=
      MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul k)
    have v := totalDegree_le_iff.mp (le_refl p.totalDegree) _ t
    rwa [map_add,Finsupp.degree_single] at v
  obtain ⟨d,g⟩ := support_nonempty.mpr h
  have t := step d g
  have e : (pderiv i p).totalDegree≤ p.totalDegree-1 := by
    rw [totalDegree_le_iff]
    intro x v
    have := step x v
    omega
  omega

lemma constant (p : MvPolynomial I ℚ) (h : ∀ i,pderiv i p=0) : p=C (p.coeff 0) := by
  ext d
  rw [coeff_C]
  by_cases n : d=0
  · simp [n]
  obtain ⟨i,g⟩ : ∃ i,d i≠0 := by
    by_contra! k
    exact n (Finsupp.ext k)
  have v := coeff_pderiv (i:=i) p (d-Finsupp.single i 1)
  rw [h i,AddMonoidAlgebra.coeff_zero,tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr g))] at v
  simpa [n,Ne.symm n] using (mul_eq_zero.mp v.symm).resolve_right (by positivity)

theorem independent {x : I → F}
    (t : ∀ p : MvPolynomial I ℚ,aeval x p=0 → ∀ i,aeval x (pderiv i p)=0) :
    AlgebraicIndependent ℚ x := by
  rw [algebraicIndependent_iff]
  intro p
  induction p using WellFounded.induction (measure (fun p : MvPolynomial I ℚ => p.totalDegree)).wf with
  | h p ih =>
    intro e
    have s (i : I) : pderiv i p=0 := by
      by_contra w
      exact w (ih _ (degree p i w) (t p e i))
    rw [constant p s,aeval_C] at e
    rw [constant p s,(algebraMap ℚ F).injective (by simpa using e : algebraMap ℚ F (p.coeff 0)=algebraMap ℚ F 0),map_zero]

#print axioms degree
#print axioms constant
#print axioms independent
end
end SigmaResidueTest

/-! Reduction commutes with rational polynomial evaluation on regular coordinates. -/

namespace SigmaResidueTest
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
open SigmaPrimeResidue MvPolynomial

variable {I : Type} {F : Type} [Field F] [CharZero F]
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x : I → U u} {z : U u} {K : IntermediateField ℚ (U u)}
variable {f : Reduction l z F} {δ : Derivation ℚ (U u) (U u)}

lemma base (q : ℚ) : algebraMap ℚ (U u) q∈regular l := by
  have e := (algebraMap (Base l) (U u)).toRatAlgHom.commutes q
  rw [←e]
  exact (regular l).algebraMap_mem _

lemma rational (f : Reduction l z F) (q : ℚ) :
    f.red (algebraMap ℚ (U u) q)=algebraMap ℚ F q := by
  have e := (algebraMap (Base l) (U u)).toRatAlgHom.commutes q
  rw [←e]
  refine (f.of_mem ((regular l).algebraMap_mem (algebraMap ℚ (Base l) q))).trans ?_
  exact (f.hom.comp (algebraMap (Base l) (regular l))).toRatAlgHom.commutes q

lemma transfer (f : Reduction l z F) (s : ∀ i,x i∈regular l) (m : ∀ i,x i∈K)
    (p : MvPolynomial I ℚ) :
    aeval x p∈K ∧ aeval x p∈regular l ∧ f.red (aeval x p)=aeval (f.red ∘ x) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C,aeval_C]
    exact ⟨K.algebraMap_mem _,base _,rational _ _⟩
  | add p q h k =>
    rw [map_add,map_add,f.add h.2.1 k.2.1,h.2.2,k.2.2]
    exact ⟨add_mem h.1 k.1,add_mem h.2.1 k.2.1,rfl⟩
  | mul_X p i h =>
    rw [map_mul,map_mul,aeval_X,aeval_X,f.mul h.2.1 (s i),h.2.2]
    exact ⟨mul_mem h.1 (m i),mul_mem h.2.1 (s i),rfl⟩

#print axioms base
#print axioms rational
#print axioms transfer
end
end SigmaResidueTest

/-! Test residual independence using derivations that preserve regularity and annihilate the modulus. -/

namespace SigmaResidueTest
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
open SigmaPrimeResidue MvPolynomial

variable {I : Type} {F : Type} [Field F] [CharZero F]
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x : I → U u} {z : U u} {K : IntermediateField ℚ (U u)}
variable {f : Reduction l z F} {δ : Derivation ℚ (U u) (U u)}

lemma rule {i : I} (t : ∀ j,j≠i → δ (x j)=0) (p : MvPolynomial I ℚ) :
    δ (aeval x p)=δ (x i)*aeval x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C,Derivation.map_algebraMap,pderiv_C,map_zero,mul_zero]
  | add p q h k => rw [map_add,map_add,map_add,map_add,h,k,mul_add]
  | mul_X p j h =>
    rw [map_mul,aeval_X,Derivation.leibniz,h,pderiv_mul,map_add,map_mul,map_mul,aeval_X]
    by_cases e : j=i
    · rw [e,pderiv_X_self,map_one,smul_eq_mul,smul_eq_mul]
      ring
    rw [t j e,pderiv_X_of_ne e,map_zero,smul_eq_mul,smul_eq_mul]
    ring

structure Tangent (l : Tendsto N u atTop) (K : IntermediateField ℚ (U u))
    (z : U u) (δ : Derivation ℚ (U u) (U u)) : Prop where
  vanish : δ z=0
  good : ∀ x∈K,x∈regular l → δ x∈regular l

lemma Tangent.divides (h : Tangent l K z δ) (k : z∈K) (n : z≠0) {y : U u} (v : y∈K)
    (m : SigmaPrimeResidue.Div l z y) : SigmaPrimeResidue.Div l z (δ y) := by
  obtain ⟨a,p,rfl⟩ := m
  have t := div_mem v k
  rw [mul_div_cancel_left₀ _ n] at t
  refine ⟨_,h.good a t p,?_⟩
  rw [Derivation.leibniz,h.vanish,smul_zero,add_zero,smul_eq_mul]

theorem test (s : ∀ i,x i∈regular l) (m : ∀ i,x i∈K) (p : LargePrime l z) (k : z∈K)
    (d : ∀ i,∃ δ : Derivation ℚ (U u) (U u),Tangent l K z δ ∧
      (∀ j,j≠i → δ (x j)=0) ∧ f.red (δ (x i))≠0) :
    AlgebraicIndependent ℚ (f.red ∘ x) := by
  apply independent
  intro P a i
  obtain ⟨δ,h,t,n⟩ := d i
  obtain ⟨e,g,w⟩ := transfer f s m P
  have r := h.divides k p.nz e ((f.zero_iff g).mp (w.trans a))
  have b := (f.zero_iff (h.good _ e g)).mpr r
  obtain ⟨_,j,o⟩ := transfer f s m (pderiv i P)
  rw [rule t,f.mul (h.good _ (m i) (s i)) j,o] at b
  exact (mul_eq_zero.mp b).resolve_left n

#print axioms rule
#print axioms Tangent.divides
#print axioms test
end
end SigmaResidueTest
