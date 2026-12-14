import SigmaAddCoordinateAll

/-! Rank and closure facts for finite families in characteristic zero. -/

namespace SigmaIntersection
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
open ArithmeticJacobian hiding logdet
open SigmaRelativeBudget

variable {E I J : Type} [Field E] [CharZero E] {x : I → E} {y : J → E} {t z : E}
variable {δ : Derivation ℚ E E}

lemma hull_le (h : ∀ i,x i∈Hull y) : Hull x≤ Hull y := by
  show (adjoin ℚ (Set.range x)).acl≤(adjoin ℚ (Set.range y)).acl
  rw [←acl_acl (adjoin ℚ (Set.range y))]
  apply acl_mono
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  exact h i

lemma stable (d : ∀ i,δ (x i)∈Hull x) (m : t∈Hull x) : δ t∈Hull x := by
  refine mem_acl.mpr (SigmaBracketBound.alg_deriv δ ?_ (mem_acl.mp m))
  rintro _ ⟨i,rfl⟩
  exact mem_acl.mp (d i)

lemma FiberStable (d : Fiber x t δ) (m : z∈Hull (extend x t)) :
    δ z∈Hull (extend x t) := by
  apply stable _ m
  rintro (i|i)
  · change δ (x i)∈_
    rw [d.fixed]
    exact zero_mem _
  change δ t∈_
  rw [d.own]
  exact one_mem _

theorem dimension [Fintype I] [Fintype J] (h : AlgebraicIndependent ℚ x)
    (m : ∀ i,x i∈Hull y) : Fintype.card I≤ Fintype.card J := by
  let V := Submodule.span E (Set.range (D ℚ E ∘ y))
  have n (i) : D ℚ E (x i)∈V := by
    unfold V
    rw [←dSpan_range,mem_dSpan]
    exact m i
  let v : I → V := fun i => ⟨_,n i⟩
  have b : LinearIndependent E v :=
    LinearIndependent.of_comp V.subtype (ai_iff_li_differential.mp h)
  have : FiniteDimensional E V := FiniteDimensional.span_of_finite E (Set.finite_range _)
  exact b.fintype_card_le_finrank.trans (finrank_range_le_card (R:=E) (D ℚ E ∘ y))

theorem fresh [Fintype I] [Fintype J] (h : AlgebraicIndependent ℚ x) (y : J → E)
    (n : Fintype.card J< Fintype.card I) : ∃ i,x i∉Hull y := by
  by_contra! w
  exact n.not_ge (dimension h w)

#print axioms hull_le
#print axioms stable
#print axioms FiberStable
#print axioms dimension
#print axioms fresh
end
end SigmaIntersection

/-! The intersection of two one-coordinate extensions containing a common independent family is exactly its algebraic closure, provided one extension has a fresh element. -/

namespace SigmaIntersection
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
open ArithmeticJacobian hiding logdet
open SigmaRelativeBudget

variable {E I J : Type} [Field E] [CharZero E] {x : I → E} {y : J → E} {t z : E}
variable {δ : Derivation ℚ E E}

variable {a w : I → E} {v : E}

lemma add_le (h : Hull a≤ Hull y) (m : t∈Hull y) :
    Hull (extend a t)≤ Hull y := by
  apply hull_le
  rintro (i|i)
  · exact h (axis _ i)
  exact m

theorem meet [Fintype I] (p : AlgebraicIndependent ℚ a)
    (A : Hull a≤ Hull (extend x t)) (B : Hull a≤ Hull (extend w t))
    (n : z∉Hull (extend x t)) (m : z∈Hull w)
    (u : v∈Hull (extend x t)) (r : v∈Hull (extend w t)) : v∈Hull a := by
  by_contra h
  have g := grows (grows p h) (show z∉Hull (extend a v) from fun e => n (add_le A u e))
  have b : Hull (extend (extend a v) z)≤ Hull (extend w t) := add_le (add_le B r) (inc m)
  have e := dimension g (y:=extend w t) (fun i => b (axis _ i))
  simp only [Fintype.card_sum,Fintype.card_unit] at e
  omega

theorem preserves [Fintype I] (p : AlgebraicIndependent ℚ a)
    (A : Hull a≤ Hull (extend x t)) (B : Hull a≤ Hull (extend w t))
    (n : z∉Hull (extend x t)) (m : z∈Hull w)
    (d : Fiber x t δ) (k : Fiber w t δ)
    (u : v∈Hull a) : δ v∈Hull a :=
  meet p A B n m (FiberStable d (A u)) (FiberStable k (B u))

#print axioms add_le
#print axioms meet
#print axioms preserves
end
end SigmaIntersection

/-! Construct a partial derivative fixing two different bases for the same input. -/

namespace SigmaIntersection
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

variable {E I J : Type} [Field E] [CharZero E] {x : I → E} {y : J → E} {t z : E}
variable {δ : Derivation ℚ E E}

lemma transverse (d : Fiber x t δ) : t∉Hull x := fun h => one_ne_zero (d.own.symm.trans (d.zero h))

lemma separate (p : AlgebraicIndependent ℚ x) (g : t∉Hull x) (n : z∉Hull (extend x t)) :
    ∃ δ : Derivation ℚ E E,Fiber x t δ ∧ ∀ y∈Hull (extend x z),δ y=0 := by
  obtain ⟨d,k⟩ := coordinates (grows (grows p g) n)
  let δ := d (.inl (.inr ()))
  have h : Fiber x t δ := by
    constructor
    · intro i
      simpa only [extend,Sum.elim_inl,Sum.inl.injEq,reduceCtorEq,↓reduceIte] using
        k.dual (.inl (.inr ())) (.inl (.inl i))
    simpa only [extend,Sum.elim_inl,Sum.elim_inr,↓reduceIte] using
      k.dual (.inl (.inr ())) (.inl (.inr ()))
  have e : δ z=0 := by
    simpa only [extend,Sum.elim_inr,reduceCtorEq,↓reduceIte] using
      k.dual (.inl (.inr ())) (.inr ())
  refine ⟨δ,h,?_⟩
  intro b hb
  apply deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp hb)
  rintro _ ⟨i,rfl⟩
  rcases i with i|i
  · exact h.fixed i
  exact e

#print axioms transverse
#print axioms separate
end
end SigmaIntersection

/-! Use two other samples to ensure that a normalized derivative belongs to the field of its own sample. -/

namespace SigmaIntersection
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

variable {I J : Type} [Fintype I] [Fintype J] {u : Ultrafilter ℕ} {N : ℕ → ℕ}
variable {l : Tendsto N u atTop} {x : I → U u} {q a r : U u}
variable {y : J → I → U u} {t z : J → U u}

def Saturated (l : Tendsto N u atTop) (x : I → U u) := ∃ d g,Covered l x d g

structure Branch (l : Tendsto N u atTop) (q : U u) (x : I → U u) (a r : U u) : Prop where
  sat : Saturated l x
  base : q∈Hull x
  input : a∈Hull x
  scale : r∈Hull x
  added : ∀ (w : I → U u) (δ : Derivation ℚ (U u) (U u)),
    Saturated l w → q∈Hull w → Fiber w a δ →
      Hull x≤ Hull (extend w a) ∧ Control l (Hull (extend w a)) δ r

structure Safe (l : Tendsto N u atTop) (A : IntermediateField ℚ (U u))
    (D : Derivation ℚ (U u) (U u)) : Prop where
  stable : ∀ y∈A,D y∈A
  grade : ∀ y∈A,∀ m,Grade l y m → Grade l (D y) m

lemma Saturated.ind (h : Saturated l x) : AlgebraicIndependent ℚ x := by
  obtain ⟨_,_,w⟩ := h
  exact w.1.ai

theorem branch (h : Saturated l x) (m : q∈Hull x) (b : ∀ j,Branch l q (y j) (t j) (z j))
    (a : AlgebraicIndependent ℚ t) (r : Fintype.card I+1< Fintype.card J) :
    ∃ j,∃ D : Derivation ℚ (U u) (U u),D q=0 ∧ D (t j)=z j ∧ Safe l (Hull (y j)) D := by
  obtain ⟨j,f⟩ := fresh a x (by omega)
  obtain ⟨k,g⟩ := fresh a (extend x (t j)) (by simpa using r)
  obtain ⟨δ,p,n⟩ := separate h.ind f g
  obtain ⟨A,B⟩ := (b j).added x δ h m p
  have h' : t k∉Hull x := fun e => g (inc e)
  obtain ⟨w,u⟩ := coordinates (grows h.ind h')
  have c := ((b k).added x _ h m (fiber u)).1
  have q' : Fiber (y k) (t j) δ := ⟨fun i => n _ (c (axis (y k) i)),p.own⟩
  have v := ((b j).added (y k) δ (b k).sat (b k).base q').1
  refine ⟨j,z j • δ,?_,?_,?_,?_⟩
  · change z j*δ q=0
    rw [p.zero m,mul_zero]
  · change z j*δ (t j)=z j
    rw [p.own,mul_one]
  · intro s hs
    exact mul_mem (b j).scale (preserves (b j).sat.ind A v g (b k).input p q' hs)
  intro s hs
  exact B s (A hs)

#print axioms Saturated.ind
#print axioms branch
end
end SigmaIntersection
