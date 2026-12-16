import SigmaFirstFrameAll

/-! At most one algebraically independent coefficient of negligible height can lie in the triple field. -/

namespace SigmaSmallField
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
open SigmaIntersection SigmaGradeRing SigmaPrimeResidue SigmaPrimeFace
open SigmaGenericPair (variableAt)
open SigmaNormalized
open SigmaFirstFrame

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}

lemma rational (S : Subfield (U u)) (m : ℚ) : algebraMap ℚ (U u) m∈S := by
  rw [←S.subtype.toRatAlgHom.commutes m]
  exact (algebraMap ℚ S m).property

lemma down {I J : Type} {x : I → U u} {y : J → U u} (g : ∀ i,x i∈Base l)
    (a : AlgebraicIndependent (Base l) y) :
    AlgebraicIndependent (adjoin ℚ (Set.range x)) y := by
  let B := (Base l).toIntermediateField (rational (Base l))
  let A := adjoin ℚ (Set.range x)
  have t : A≤ B := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact g i
  have a' : AlgebraicIndependent B y := a
  let alg : Algebra A B := (inclusion t).toRingHom.toAlgebra
  let tower : IsScalarTower A B (U u) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have j : AlgebraicIndependent A y := a'.restrictScalars (algebraMap A B).injective
  exact j

lemma thin {I J : Type} [Fintype I] [Fintype J] {p : I → U u} {t : J → U u}
    (s : Space l K q a r b z c) (v : AlgebraicIndependent (Base l) p)
    (pq : ∀ i,p i∈K) (w : Fintype.card I=2) (m : ∀ j,t j∈Ground l K)
    (h : AlgebraicIndependent ℚ t) : Fintype.card J≤1 := by
  have g : AlgebraicIndependent ℚ (Sum.elim t p) :=
    ai_sum_iff.mpr ⟨h,down (fun j => (m j).2) v⟩
  have k := dimension g (y:=![q,a,r]) (by
    rw [s.root]
    rintro (j|i)
    · exact (m j).1
    exact pq i)
  rw [Fintype.card_sum,w,Fintype.card_fin] at k
  omega

#print axioms rational
#print axioms down
#print axioms thin
end
end SigmaSmallField

/-! The bound on the number of independent coefficients persists under residue field embeddings. -/

namespace SigmaSmallField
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
open SigmaIntersection SigmaGradeRing SigmaPrimeResidue SigmaPrimeFace
open SigmaGenericPair (variableAt)
open SigmaNormalized
open SigmaFirstFrame

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}

structure Slim (l : Tendsto N u atTop) (K : IntermediateField ℚ (U u)) : Prop where
  bound : ∀ {I : Type} [Fintype I] (t : I → Ground l K),
    AlgebraicIndependent ℚ t → Fintype.card I≤1

lemma slim {I : Type} [Fintype I] {p : I → U u}
    (s : Space l K q a r b z c) (v : AlgebraicIndependent (Base l) p)
    (pq : ∀ i,p i∈K) (w : Fintype.card I=2) : Slim l K := by
  constructor
  intro J _ t h
  let f := (Ground l K).subtype
  exact thin s v pq w (t:=f ∘ t) (fun j => (t j).property)
    (h.map' (f:=f.toRatAlgHom) f.injective)

variable {L : Type} [Field L] [CharZero L]
variable {ρ : Reduction l z L}

def embed (ρ : Reduction l z L) (K : IntermediateField ℚ (U u)) : Ground l K →+* L :=
  ρ.hom.comp ((algebraMap (Base l) (regular l)).comp (Subfield.inclusion (show Ground l K≤ Base l from inf_le_right)))

omit [CharZero L] in
lemma embed_apply (ρ : Reduction l z L) (m : x∈Ground l K) :
    embed ρ K ⟨x,m⟩=ρ.red x := (ρ.of_mem (ground_reg m)).symm

lemma image (s : Slim l K) (ρ : Reduction l z L) {x : U u} (w : x∈Ground l K)
    (d : Transcendental ℚ (ρ.red x)) {y : U u} (p : y∈Ground l K) :
    ρ.red y∈Hull (fun _ : Unit => ρ.red x) := by
  by_contra h
  let t : Unit ⊕ Unit → Ground l K := Sum.elim (fun _ => ⟨x,w⟩) (fun _ => ⟨y,p⟩)
  have eq : embed ρ K ∘ t=extend (fun _ : Unit => ρ.red x) (ρ.red y) := by
    funext i
    rcases i with i|i
    · exact embed_apply ρ w
    exact embed_apply ρ p
  have a : AlgebraicIndependent ℚ (embed ρ K ∘ t) := by
    rw [eq]
    exact grows (algebraicIndependent_unique_type_iff.mpr d) h
  have j := s.bound t (AlgebraicIndependent.of_comp (embed ρ K).toRatAlgHom a)
  simp at j

#print axioms slim
#print axioms embed_apply
#print axioms image
end
end SigmaSmallField

/-! Exchange on a one-variable algebraic field and specialization at arbitrary constants. -/

namespace SigmaSmallField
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
open SigmaIntersection SigmaGradeRing SigmaPrimeResidue SigmaPrimeFace
open SigmaGenericPair (variableAt)
open SigmaNormalized
open SigmaFirstFrame

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}

variable {L : Type} [Field L] [CharZero L] {x y t : L}

abbrev line (t : L) := Hull (fun _ : Unit => t)

lemma self (x : L) : x∈line x := axis (fun _ : Unit => x) ()

lemma trans {I : Type} {v : I → L} (h : x∉Hull v) : Transcendental (Hull v) x := by
  intro w
  have t := mem_acl.mpr w
  unfold Hull at t
  rw [acl_acl] at t
  exact h t

lemma separate (p : AlgebraicIndependent ℚ ![x,y]) : x∉line y := by
  intro h
  have k := dimension p (y:=fun _ : Unit => y) (by
    intro i
    fin_cases i
    · exact h
    exact self y)
  simp at k

lemma exchange (p : Transcendental ℚ y) (g : t∉line y) :
    Transcendental ℚ t ∧ Transcendental (line t) y := by
  have h : AlgebraicIndependent ℚ (fun _ : Unit => y) :=
    algebraicIndependent_unique_type_iff.mpr p
  have b := grows h g
  refine ⟨b.transcendental (.inr ()),trans ?_⟩
  intro w
  have j := dimension b (y:=fun _ : Unit => t) (by
    rintro (i|i)
    · exact w
    exact self t)
  simp at j

omit [CharZero L] in
lemma specialize {k : Type} [Field k] [Algebra k L] (h : Transcendental k x)
    (P : Polynomial k) (p : Polynomial.aeval x P=0) (s : k) : Polynomial.eval s P=0 := by
  rw [transcendental_iff_injective.mp h (p.trans (map_zero _).symm),Polynomial.eval_zero]

#print axioms self
#print axioms trans
#print axioms separate
#print axioms exchange
#print axioms specialize
end
end SigmaSmallField
