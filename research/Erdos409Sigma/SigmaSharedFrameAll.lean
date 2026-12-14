import SigmaSharedBoundAll

/-! Algebraic dependence and the derivative at a pair commute with embeddings of characteristic-zero fields. -/

namespace SigmaSharedFrame
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound SigmaCopies

variable {K L E : Type} [Field K] [Field L] [Field E] [CharZero K] [CharZero L] [CharZero E]
variable {I : Type} {q a x y : K} {δ : Derivation ℚ K K}

def Plane (q a : K) := adjoin ℚ ({q,a} : Set K)

lemma extend (f : K →+* E) (δ : Derivation ℚ K K) :
    ∃ d : Derivation ℚ E E,∀ x,d (f x)=f (δ x) := by
  let : Algebra K E := f.toAlgebra
  let : IsScalarTower ℚ K E := IsScalarTower.of_algebraMap_eq fun t => by simp
  obtain ⟨d,h,_⟩ := extend_derivation (algebraicIndependent_empty_type
    (K:=K) (x:=fun _ : Empty => (0:E))) δ (fun _ => 0)
  exact ⟨d,h⟩

lemma plane_map (f : K →+* E) :
    IsAlgebraic (Plane (f q) (f a)) (f x) ↔ IsAlgebraic (Plane q a) x := by
  rw [←mem_acl,←mem_acl,←map_mem_acl f.toRatAlgHom,Plane,Plane,adjoin_map]
  simp only [Set.image_insert_eq,Set.image_singleton]
  rfl

theorem transport (f : K →+* E) (d : Derivation ℚ E E) (δ : Derivation ℚ K K)
    (e : IsAlgebraic (Plane q a) x)
    (hq : d (f q)=f (δ q)) (ha : d (f a)=f (δ a)) : d (f x)=f (δ x) := by
  obtain ⟨D,h⟩ := extend f δ
  rw [←h]
  apply deriv_eq_of_isAlgebraic_adjoin (s:={f q,f a}) ((plane_map f).mpr e)
  rintro _ (rfl|m)
  · exact hq.trans (h _).symm
  rw [Set.mem_singleton_iff.mp m]
  exact ha.trans (h _).symm

#print axioms extend
#print axioms plane_map
#print axioms transport
end
end SigmaSharedFrame

/-! Normalize only the shared axis by its logarithm. -/

namespace SigmaSharedFrame
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound SigmaCopies

variable {K L E : Type} [Field K] [Field L] [Field E] [CharZero K] [CharZero L] [CharZero E]
variable {I : Type} {q : K} {a x p : I → K} {b : Basis (Unit ⊕ I) K Ω[K⁄ℚ]}

abbrev tuple (q : K) (a : I → K) := Sum.elim (fun _ : Unit => q) a

structure Axes (q : K) (a : I → K) (b : Basis (Unit ⊕ I) K Ω[K⁄ℚ]) : Prop where
  shared : ∀ i,b (.inl i)=dlog ℚ q
  input : ∀ j,b (.inr j)=D ℚ K (a j)

lemma axes (t : IsTranscendenceBasis ℚ (tuple q a)) :
    ∃ b,Axes q a b := by
  have n : q≠0 := t.1.ne_zero (.inl ())
  let c : Unit ⊕ I → Kˣ := Sum.elim (fun _ => (Units.mk0 q n)⁻¹) (fun _ => 1)
  refine ⟨(kaehlerBasis t).unitsSMul c,fun i => ?_,fun i => ?_⟩
  · rw [Basis.unitsSMul_apply,kaehlerBasis_apply]
    rfl
  rw [Basis.unitsSMul_apply,kaehlerBasis_apply]
  change (1:K) • D ℚ K (a i) = _
  rw [one_smul]

def partialAt (b : Basis (Unit ⊕ I) K Ω[K⁄ℚ]) (i : I) :=
  (b.coord (.inr i)).compDer (D ℚ K)

lemma Axes.fixed (h : Axes q a b) (i : I) : partialAt b i q=0 := by
  change (b.coord (.inr i)) (D ℚ K q)=0
  by_cases n : q=0
  · rw [n,map_zero,map_zero]
  have z : b.coord (.inr i) (b (.inl ()))=0 := by simp [Basis.coord_apply]
  rw [h.shared,dlog,map_smul,smul_eq_mul] at z
  exact (mul_eq_zero.mp z).resolve_left (inv_ne_zero n)

lemma Axes.own (h : Axes q a b) (j : I) : partialAt b j (a j)=1 := by
  change b.coord (.inr j) (D ℚ K (a j))=1
  rw [←h.input]
  simp [Basis.coord_apply]

#print axioms axes
#print axioms Axes.fixed
#print axioms Axes.own
end
end SigmaSharedFrame

/-! The chosen derivatives vanish on other arms. On their own arm the projected derivative is the original one. -/

namespace SigmaSharedFrame
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound SigmaCopies

variable {K L E : Type} [Field K] [Field L] [Field E] [CharZero K] [CharZero L] [CharZero E]
variable {I : Type} {q : K} {a x p : I → K} {b : Basis (Unit ⊕ I) K Ω[K⁄ℚ]}

lemma Axes.off (h : Axes q a b) {i j : I} (n : i≠j)
    {z : K} (g : IsAlgebraic (Plane q (a j)) z) : partialAt b i z=0 := by
  apply deriv_zero_of_isAlgebraic_adjoin (s:={q,a j}) g
  rintro _ (rfl|m)
  · exact h.fixed i
  rw [Set.mem_singleton_iff.mp m]
  change b.coord (.inr i) (D ℚ K (a j))=0
  rw [←h.input]
  simp [Basis.coord_apply,n]

lemma Axes.formula (h : Axes q a b) (w : ∀ j, IsAlgebraic (Plane q (a j)) (x j)) (i j : I) :
    b.coord (.inr i) (D ℚ K (x j))=partialAt b j (x j)*b.coord (.inr i) (b (.inr j)) := by
  by_cases e : i=j
  · subst i
    rw [show b.coord (.inr j) (b (.inr j))=1 by simp [Basis.coord_apply],mul_one]
    rfl
  change partialAt b i (x j)=_
  rw [h.off e (w j)]
  simp [Basis.coord_apply,e]

variable {f : K →+* E} {g : I → L →+* E} {q₀ a₀ x₀ : L} {δ : Derivation ℚ L L}

lemma appears (f : K →+* E) (g : L →+* E) {q a w : K}
    (hq : f q=g q₀) (ha : f a=g a₀) (hw : f w=g x₀)
    (d : IsAlgebraic (Plane q₀ a₀) x₀) : IsAlgebraic (Plane q a) w := by
  rw [←plane_map f,hq,ha,hw,plane_map]
  exact d

lemma Axes.project (h : Axes q a b) (j : I)
    (hq : f q=g j q₀) (ha : f (a j)=g j a₀) (hx : f (x j)=g j x₀)
    (fq : δ q₀=0) (fa : δ a₀=1) (d : IsAlgebraic (Plane q₀ a₀) x₀) :
    f (partialAt b j (x j))=g j (δ x₀) := by
  obtain ⟨D,l⟩ := extend f (partialAt b j)
  rw [←l,hx]
  apply transport (g j) D δ d
  · rw [←hq,l,h.fixed,fq,map_zero,map_zero]
  rw [←ha,l,h.own,fa,map_one,map_one]

#print axioms Axes.off
#print axioms Axes.formula
#print axioms appears
#print axioms Axes.project
end
end SigmaSharedFrame

/-! An independent family is a transcendence basis of the model when each added coordinate depends on its own pair. -/

namespace SigmaSharedFrame
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound SigmaCopies

variable {K L E : Type} [Field K] [Field L] [Field E] [CharZero K] [CharZero L] [CharZero E]
variable {I : Type} {q : K} {a x p : I → K} {b : Basis (Unit ⊕ I) K Ω[K⁄ℚ]}

abbrev extra (a p x : I → K) := Sum.elim a (Sum.elim p x)

lemma covers (q : K) (a : I → K) (j : I) :
    Plane q (a j)≤ adjoin ℚ (Set.range (tuple q a)) := by
  apply adjoin.mono
  rintro _ (rfl|m)
  · exact ⟨.inl (),rfl⟩
  exact ⟨.inr j,(Set.mem_singleton_iff.mp m).symm⟩

lemma generation (f : K →+* E)
    (ai : AlgebraicIndependent ℚ (tuple (f q) (f ∘ a)))
    (hp : ∀ j,IsAlgebraic (Plane q (a j)) (p j))
    (hx : ∀ j,IsAlgebraic (Plane q (a j)) (x j))
    (g : adjoin ℚ (insert q (Set.range (extra a p x)))=⊤) :
    IsTranscendenceBasis ℚ (tuple q a) := by
  have c : AlgebraicIndependent ℚ (tuple q a) := by
    apply AlgebraicIndependent.of_comp f.toRatAlgHom
    rw [show ⇑f.toRatAlgHom ∘ tuple q a=tuple (f q) (f ∘ a) by funext i;cases i <;> rfl]
    exact ai
  refine IntermediateField.tb_iff.mpr ⟨c,top_unique ?_⟩
  rw [←g]
  apply adjoin_le_iff.mpr
  rintro _ (rfl|⟨j,rfl⟩)
  · exact le_acl _ (subset_adjoin ℚ _ ⟨.inl (),rfl⟩)
  rcases j with j|(j|j)
  · exact le_acl _ (subset_adjoin ℚ _ ⟨.inr j,rfl⟩)
  · exact acl_mono (covers q a j) (mem_acl.mpr (hp j))
  exact acl_mono (covers q a j) (mem_acl.mpr (hx j))

#print axioms covers
#print axioms generation
end
end SigmaSharedFrame

/-! Realize independent copies, their equations and their derivatives in a single finitely generated field. -/

namespace SigmaSharedFrame
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound SigmaCopies

variable {K L E : Type} [Field K] [Field L] [Field E] [CharZero K] [CharZero L] [CharZero E]
variable {I : Type} {q : K} {a x p : I → K} {b : Basis (Unit ⊕ I) K Ω[K⁄ℚ]}

variable {v : Ultrafilter ℕ} {H : ℕ → ℝ} {g : I → L →+* U v}
variable {q₀ a₀ p₀ x₀ : L} {δ : Derivation ℚ L L} {w : U v}

theorem realize [Finite I] (l : Tendsto H v atTop)
    (n : AlgebraicIndependent ℚ (tuple w (fun j => g j a₀)))
    (e : ∀ j, g j q₀=w) (hq : w∈small l)
    (ha : ∀ j,g j a₀∈small l) (hp : ∀ j,g j p₀∈small l) (hx : ∀ j,g j x₀∈small l)
    (tp : IsAlgebraic (Plane q₀ a₀) p₀) (tx : IsAlgebraic (Plane q₀ a₀) x₀)
    (dq : δ q₀=0) (da : δ a₀=1) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra.EssFiniteType ℚ K)
      (f : K →+* U v) (b : Basis (Unit ⊕ I) K Ω[K⁄ℚ]) (q : K) (a p s x y : I → K),
      Model H f ∧ Frame q a p s x y b ∧ f q=w ∧
        (∀ j,f (a j)=g j a₀) ∧ (∀ j,f (p j)=g j p₀) ∧ (∀ j,f (s j)=g j (δ p₀)) ∧
        (∀ j,f (x j)=g j x₀) ∧ (∀ j,f (y j)=g j (δ x₀)) := by
  let c := extra (fun j => g j a₀) (fun j => g j p₀) (fun j => g j x₀)
  have sm : ∀ j, c j∈small l := by
    rintro (j|j|j)
    · exact ha j
    · exact hp j
    exact hx j
  obtain ⟨K,_,_,_,f,q,t,hq,ht,m,gen⟩ := makeModel l w c hq sm
  let a := fun j => t (.inl j)
  let p := fun j => t (.inr (.inl j))
  let x := fun j => t (.inr (.inr j))
  have fq (j) : f q=g j q₀ := hq.trans (e j).symm
  have fa (j) : f (a j)=g j a₀ := ht (.inl j)
  have fp (j) : f (p j)=g j p₀ := ht (.inr (.inl j))
  have fx (j) : f (x j)=g j x₀ := ht (.inr (.inr j))
  have ap (j) := appears f (g j) (fq j) (fa j) (fp j) tp
  have ax (j) := appears f (g j) (fq j) (fa j) (fx j) tx
  rw [show t=extra a p x by funext i;rcases i with _|_|_ <;> rfl] at gen
  have ai : AlgebraicIndependent ℚ (tuple (f q) (f ∘ a)) := by
    rw [hq,show f ∘ a=(fun j => g j a₀) from funext fa]
    exact n
  obtain ⟨b,r⟩ := axes (generation f ai ap ax gen)
  exact ⟨K,inferInstance,inferInstance,inferInstance,f,b,q,a,p,fun j => partialAt b j (p j),x,fun j => partialAt b j (x j),
    m,⟨r.shared,r.input,r.formula ap,r.formula ax⟩,hq,fa,fp,
    fun j => r.project j (fq j) (fa j) (fp j) dq da tp,
    fx,fun j => r.project j (fq j) (fa j) (fx j) dq da tx⟩

#print axioms realize
end
end SigmaSharedFrame
