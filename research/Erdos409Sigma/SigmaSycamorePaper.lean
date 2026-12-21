import SigmaYewPaper

/-! Transfer of double contact in a differential ring of transcendence degree two. -/

/-! A transient parameter is transcendental over a coordinate with transcendental residue. -/

namespace SigmaSycamore
noncomputable section
open Polynomial SigmaContact
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [IsDomain K] [Field R]
variable [Algebra F K] [Algebra F R]
variable {z t y x : K} {φ : K →ₐ[F] R} {D T Z : K →+ K}

omit [IsDomain K] in
lemma faithful (h : Transcendental F (φ z)) (a : x ∈ Algebra.adjoin F {z}) (b : x ≠ 0) :
    φ x ≠ 0 := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at a
  obtain ⟨p,rfl⟩ := a
  intro m
  have e : p = 0 := transcendental_iff_injective.mp h (by
    rw [aeval_algHom_apply, map_zero]
    exact m)
  exact b (by rw [e,map_zero])

lemma coordinate (h : Transcendental F (φ z)) (b : φ t = 0) (n : t ≠ 0) :
    Transcendental (Algebra.adjoin F {z}) t := by
  intro e
  obtain ⟨a,u,w,d⟩ := e.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero n)
  apply faithful h a.property (fun j => u (Subtype.ext j))
  change a.val=t*w at d
  rw [d,map_mul,b,zero_mul]

#print axioms faithful
#print axioms coordinate
end
end SigmaSycamore

/-! The first nonzero coefficient determines the order in the parameter. -/

namespace SigmaSycamore
noncomputable section
open Polynomial SigmaContact
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [IsDomain K] [Field R]
variable [Algebra F K] [Algebra F R]
variable {z t y x : K} {φ : K →ₐ[F] R} {D T Z : K →+ K}

omit [IsDomain K] in
lemma lowest (h : Transcendental F (φ z)) (b : φ t = 0)
    (g : x ∈ Algebra.adjoin F ({z} ∪ {t} : Set K)) (n : x ≠ 0) :
    ∃ k : ℕ, ∃ w : K, φ w ≠ 0 ∧ x=w*t^k := by
  let A := Algebra.adjoin F {z}
  rw [Algebra.adjoin_union_eq_adjoin_adjoin] at g
  change x ∈ Algebra.adjoin A {t} at g
  rw [Algebra.adjoin_singleton_eq_range_aeval] at g
  obtain ⟨p,rfl⟩ := g
  have a : p ≠ 0 := fun e => n (by rw [e,map_zero])
  obtain ⟨q,m,j⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p a 0
  simp only [C_0,sub_zero,X_pow_mul,X_dvd_iff] at m j
  refine ⟨rootMultiplicity 0 p,aeval t q,?_,
    (congrArg (aeval t) m).trans (by rw [map_mul,aeval_X_pow])⟩
  obtain ⟨u,d⟩ := X_dvd_sub_C (p:=q)
  have c := congrArg (aeval t) d
  rw [map_sub,aeval_C,map_mul,aeval_X] at c
  rw [eq_add_of_sub_eq c,map_add,map_mul,b,zero_mul,zero_add]
  exact faithful h (q.coeff 0).property (fun e => j (Subtype.ext e))

#print axioms lowest
end
end SigmaSycamore

/-! A nonzero stationary zero is transcendental over the two coordinates. -/

namespace SigmaSycamore
noncomputable section
open Polynomial SigmaContact
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [IsDomain K] [Field R]
variable [Algebra F K] [Algebra F R]
variable {z t y x : K} {φ : K →ₐ[F] R} {D T Z : K →+ K}
variable [Algebra ℚ K]

omit [IsDomain K] in
lemma vanish (f : Flow ℚ Z) (d : Z y = 0) (u : φ y = 0) (a : y ∣ x) (n : ℕ) :
    φ (Z^[n] x)=0 := by
  induction n generalizing x with
  | zero =>
    obtain ⟨w,rfl⟩ := a
    rw [Function.iterate_zero_apply,map_mul,u,zero_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    obtain ⟨w,rfl⟩ := a
    rw [f.prod,d,zero_mul,zero_add]
    exact dvd_mul_right .. 

lemma stationary [CharZero R] (h : Transcendental F (φ z)) (b : φ t = 0)
    (f : Flow ℚ Z) (c : φ (Z t) ≠ 0) (d : Z y = 0) (u : φ y = 0) (m : y ≠ 0) :
    Transcendental (Algebra.adjoin F ({z} ∪ {t} : Set K)) y := by
  intro g
  obtain ⟨a,i,p⟩ := g.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero m)
  obtain ⟨n,w,j,e⟩ := lowest h b a.property (fun r => i (Subtype.ext r))
  have k := vanish f d u (x:=a.val) p n
  rw [e] at k
  exact f.detect (φ:=φ.toRingHom.toRatAlgHom) (t:=t) (x:=w) b c j n k

#print axioms vanish
#print axioms stationary
end
end SigmaSycamore

/-! Motion of one parameter along a stationary divisor forces three independent elements. -/

namespace SigmaSycamore
noncomputable section
open Polynomial SigmaContact
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [IsDomain K] [Field R]
variable [Algebra F K] [Algebra F R]
variable {z t y x : K} {φ : K →ₐ[F] R} {D T Z : K →+ K}
variable [Algebra ℚ K] [CharZero R]

def triple (y t z : K) (i : Option (Option Unit)) : K :=
  i.elim y (fun j => j.elim t (fun _ => z))

lemma freedom (h : Transcendental F (φ z)) (b : φ t = 0)
    (f : Flow ℚ Z) (c : φ (Z t) ≠ 0) (d : Z y = 0) (u : φ y = 0) (m : y ≠ 0) :
    AlgebraicIndependent F (triple y t z) := by
  have p : Transcendental F z := fun ⟨g,n,e⟩ =>
    h ⟨g,n,by rw [aeval_algHom_apply,e,map_zero]⟩
  have r : t ≠ 0 := fun e => by simp [e] at c
  unfold triple
  apply AlgebraicIndependent.option_iff.mpr
  constructor
  · apply AlgebraicIndependent.option_iff.mpr
    rw [Set.range_const]
    exact ⟨algebraicIndependent_unique_type_iff.mpr p,coordinate h b r⟩
  · have e : Set.range (fun j : Option Unit => j.elim t (fun _ => z)) =
        ({z} ∪ {t} : Set K) := by
      ext v
      constructor
      · rintro ⟨_|_,rfl⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rintro (rfl|rfl)
        · exact ⟨some (),rfl⟩
        · exact ⟨none,rfl⟩
    rw [e]
    exact stationary h b f c d u m

#print axioms triple
#print axioms freedom
end
end SigmaSycamore

/-! An auxiliary derivation preserving the ring must share the double contact. -/

namespace SigmaSycamore
noncomputable section
open Polynomial SigmaContact
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [IsDomain K] [Field R]
variable [Algebra F K] [Algebra F R]
variable {z t y x : K} {φ : K →ₐ[F] R} {D T Z : K →+ K}
variable [Algebra ℚ K] [CharZero R]

omit [IsDomain K] in
lemma cross (f : Flow F D) (g : Flow F T) (y : K) :
    Flow ℚ (T y • D - D y • T) := by
  let Z := T y • D - D y • T
  have p (x : K) : Z x = T y * D x - D y * T x := rfl
  constructor
  · intro c
    refine ⟨0,?_⟩
    change Z _ = _
    rw [show algebraMap ℚ K c = c • (1:K) by rw [Algebra.smul_def,mul_one],map_rat_smul,p,f.unit,g.unit,mul_zero,mul_zero,
      sub_zero,smul_zero,map_zero]
  · intro a b
    change Z _ = Z _ * _ + _ * Z _
    rw [p,p,p,f.prod,g.prod]
    ring

theorem transfer (f : Flow F D) (g : Flow F T)
    (h : Transcendental F (φ z)) (b : φ t = 0) (c : φ (D t) ≠ 0)
    (d : φ (D y) = 0) (u : φ y = 0) (m : y ≠ 0)
    (l : ∀ v : Option (Option Unit) → K, ¬AlgebraicIndependent F v) :
    φ (T y) = 0 := by
  by_contra e
  let Z := T y • D - D y • T
  have p (x : K) : Z x = T y * D x - D y * T x := rfl
  apply l (triple y t z)
  apply freedom h b (cross f g y) _ _ u m
  · change φ (Z t) ≠ 0
    rw [p,map_sub,map_mul,map_mul,d,zero_mul,sub_zero]
    exact mul_ne_zero e c
  · change Z y = 0
    rw [p,mul_comm,sub_self]

#print axioms cross
#print axioms transfer
end
end SigmaSycamore

/-! Detect dependence by the algebraic rank of a finite list, including repeated entries. -/

namespace SigmaSycamore
noncomputable section
open scoped Classical ENat
open AlgebraicIndependent
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {I : Type} [Fintype I] {v : I → L}
variable {a q r : L} {S : Set L}

lemma rank_iff : AlgebraicIndependent F v ↔
    (matroid F L).eRk (Set.range v) = (Fintype.card I : ℕ∞) := by
  rw [← ENat.card_eq_coe_fintype_card]
  constructor
  · intro h
    have k : (matroid F L).Indep (Set.range v) := matroid_indep_iff.mpr h.to_subtype_range
    rw [k.eRk_eq_encard,← Set.image_univ,h.injective.encard_image,Set.encard_univ]
  intro h
  have j : (Set.range v).encard ≤ ENat.card I := by
    simpa only [Set.image_univ,Set.encard_univ] using Set.encard_image_le v Set.univ
  have i : (Set.range v).encard = ENat.card I :=
    j.antisymm (h.ge.trans ((matroid F L).eRk_le_encard _))
  have k : (matroid F L).Indep (Set.range v) :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range v)).mpr (h.trans i.symm)
  have m : Function.Injective v := by
    apply Set.injOn_univ.mp
    apply Set.finite_univ.injOn_of_encard_image_eq
    rwa [Set.image_univ,Set.encard_univ]
  exact (algebraicIndependent_subtype_range m).mp (matroid_indep_iff.mp k)

lemma enclosed (F : Type) [Field F] [Algebra F L] :
    (matroid F L).closure S = {x | IsAlgebraic (IntermediateField.adjoin F S) x} := by
  rw [matroid_closure_eq]
  ext x
  exact IntermediateField.isAlgebraic_adjoin_iff.symm

#print axioms rank_iff
#print axioms enclosed
end
end SigmaSycamore

/-! Products with distinct exponent vectors on an independent tuple are linearly independent. -/

namespace SigmaSycamore
noncomputable section
open scoped Classical ENat

variable {F L : Type} [Field F] [CommRing L] [Algebra F L]
variable {I : Type} [Fintype I] {v : I → L}
variable {a q r : L} {S : Set L}

open MvPolynomial in
lemma products (h : AlgebraicIndependent F v) {J : Type} (p : J → I → ℕ)
    (e : Function.Injective p) :
    LinearIndependent F (fun j => ∏ i, v i ^ p j i) := by
  let b := Finsupp.equivFunOnFinite (α:=I) (M:=ℕ)
  have i := (basisMonomials I F).linearIndependent.map' (aeval v).toLinearMap
    (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp h))
  have m := i.comp _ (b.symm.injective.comp e)
  suffices t : (aeval v).toLinearMap ∘ (basisMonomials I F) ∘ b.symm ∘ p =
      (fun j => ∏ i, v i ^ p j i) by
    rw [← t]
    exact m
  funext j
  simp only [Function.comp_apply,coe_basisMonomials,AlgHom.toLinearMap_apply,aeval_monomial,
    map_one,one_mul]
  rw [Finsupp.prod_fintype _ _ (by intro t; rw [pow_zero])]
  exact Finset.prod_congr rfl (fun w _ => congrArg (fun k => v w ^ k)
    (congrFun (b.apply_symm_apply (p j)) w))

#print axioms products
end
end SigmaSycamore

/-! A dependence in any coordinate cube bounds the algebraic rank of the three entries. -/

namespace SigmaSycamore
noncomputable section
open scoped Classical ENat
open AlgebraicIndependent
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {I : Type} [Fintype I] {v : I → L}
variable {a q r : L} {S : Set L}
open SigmaContact

lemma cube {d : ℕ} (h : AlgebraicIndependent F ![a,q,r]) :
    LinearIndependent F (powers a q r d) := by
  let f (c : Cube d) := ![c.1.val,c.2.1.val,c.2.2.val]
  have e : Function.Injective f := by
    intro c b i
    exact Prod.ext (Fin.ext (congrFun i 0)) (Prod.ext
      (Fin.ext (congrFun i 1)) (Fin.ext (congrFun i 2)))
  simpa [Fin.prod_univ_three,f] using! products h f e

lemma upper {d : ℕ} (n : ¬LinearIndependent F (powers a q r d)) :
    (matroid F L).eRk {a,q,r} < 3 := by
  have e : Set.range ![a,q,r] = {a,q,r} := by
    ext x
    simp [eq_comm,or_comm,or_left_comm]
  have k := mt (rank_iff (F:=F) (v:=![a,q,r])).mpr (mt cube n)
  rw [e,Fintype.card_fin] at k
  refine lt_of_le_of_ne (((matroid F L).eRk_le_encard _).trans ?_) (by simpa using k)
  calc
    _ ≤ ({q,r} : Set L).encard + 1 := Set.encard_insert_le _ _
    _ ≤ ({r} : Set L).encard + 1 + 1 := add_le_add_left (Set.encard_insert_le _ _) _
    _ = 3 := by norm_num

#print axioms cube
#print axioms upper
end
end SigmaSycamore

/-! Read both bounds on the algebraic rank inside a subfield. -/

namespace SigmaSycamore
noncomputable section
open scoped Classical ENat
open AlgebraicIndependent
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {I : Type} [Fintype I] {v : I → L}
variable {a q r : L} {S : Set L}

lemma count (h : AlgebraicIndependent F v)
    (i : ∀ j, IsAlgebraic (IntermediateField.adjoin F S) (v j)) :
    (Fintype.card I : ℕ∞) ≤ (matroid F L).eRk S := by
  have e : Set.range v ⊆ (matroid F L).closure S := by
    rw [enclosed]
    rintro _ ⟨j,rfl⟩
    exact i j
  rw [← rank_iff.mp h,← (matroid F L).eRk_closure_eq S]
  exact (matroid F L).eRk_mono e

lemma at_least {v : Bool → L} (h : AlgebraicIndependent F v)
    (i : ∀ j, v j ∈ IntermediateField.adjoin F S) :
    2 ≤ (matroid F L).eRk S := by
  simpa using count (S:=S) h (fun j =>
    isAlgebraic_algebraMap (⟨_,i j⟩ : IntermediateField.adjoin F S))

lemma sparse {K : Type} [CommRing K] [Algebra F K] (f : K →ₐ[F] L)
    (e : Function.Injective f) (b : (matroid F L).eRk S < 3)
    (d : ∀ x, IsAlgebraic (IntermediateField.adjoin F S) (f x)) :
    ∀ v : Option (Option Unit) → K, ¬AlgebraicIndependent F v := by
  intro v h
  have l := count (S:=S) (h.map' e) (fun j => d (v j))
  exact b.not_ge (by simpa using l)

#print axioms count
#print axioms at_least
#print axioms sparse
end
end SigmaSycamore

/-! If one coordinate is algebraic over the other two, the remaining pair supplies two independent directions. -/

namespace SigmaSycamore
noncomputable section
open scoped Classical ENat
open AlgebraicIndependent
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {I : Type} [Fintype I] {v : I → L}
variable {a q r : L} {S : Set L}

lemma remove (h : IsAlgebraic (IntermediateField.adjoin F S) a) :
    (matroid F L).eRk (insert a S) ≤ (matroid F L).eRk S := by
  have i : a ∈ (matroid F L).closure S := by rw [enclosed]; exact h
  exact ((matroid F L).eRk_mono (Set.insert_subset i
    ((matroid F L).subset_closure S (by simp)))).trans ((matroid F L).eRk_closure_eq S).le

lemma remaining (l : 2 ≤ (matroid F L).eRk {a,q,r})
    (h : IsAlgebraic (IntermediateField.adjoin F {q,r}) a) :
    Transcendental (IntermediateField.adjoin F {r}) q := by
  intro j
  have i := (((l.trans (remove h)).trans (remove j)).trans
    ((matroid F L).eRk_le_encard {r}))
  norm_num at i

#print axioms remove
#print axioms remaining
end
end SigmaSycamore

/-! Use the two independent coordinates to produce quadratically many directions. -/

namespace SigmaSycamore
noncomputable section
open Module SigmaContact
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Field R]
variable [Algebra F K] [Algebra F R]
variable {z t y x : K} {φ : K →ₐ[F] R} {D T Z : K →+ K}
variable {d : ℕ} {q : K}
open Algebra

def pair (x q : K) (j : Bool) := if j then x else q
abbrev Index (d : ℕ) := Fin (d+1) × Fin (d+1)
def pairPowers (x q : K) (d : ℕ) (i : Index d) := x^i.1.val*q^i.2.val

def rect (F : Type) [Field F] [Algebra F K] (x q : K) (d : ℕ) :=
  Submodule.span F (Set.range (pairPowers x q d))

instance : FiniteDimensional F (rect F x q d) := Module.Finite.span_of_finite _ (Set.finite_range _)

lemma pair_free (h : AlgebraicIndependent F (pair x q)) :
    LinearIndependent F (pairPowers x q d) := by
  let p (i : Index d) (j : Bool) := if j then i.1.val else i.2.val
  have e : Function.Injective p := fun _ _ a =>
    Prod.ext (Fin.ext (congrFun a true)) (Fin.ext (congrFun a false))
  simpa [Fintype.prod_bool,p,pair,mul_comm] using! products h p e

lemma size (h : AlgebraicIndependent F (pair x q)) (d : ℕ) :
    finrank F (rect F x q d) = (d+1)^2 := by
  rw [rect,finrank_span_eq_card (pair_free h)]
  simp [Index,pow_two]

#print axioms pair
#print axioms pairPowers
#print axioms rect
#print axioms pair_free
#print axioms size
end
end SigmaSycamore

/-! The rectangle is stable and its image lies in the algebra of the two residues. -/

namespace SigmaSycamore
noncomputable section
open Module SigmaContact
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Field R]
variable [Algebra F K] [Algebra F R]
variable {z t y x : K} {φ : K →ₐ[F] R} {D T Z : K →+ K}
variable {d : ℕ} {q : K}
open Algebra

lemma invariant (f : Flow F D) (b : D x = 0) (e : D q=q)
    (p : y ∈ rect F x q d) : D y ∈ rect F x q d := by
  induction p using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u,rfl⟩ := hy
    have i : D x=(0:F) • x := by rwa [zero_smul]
    have j : D q=(1:F) • q := by rwa [one_smul]
    unfold pairPowers
    rw [f.combine (f.weight _ _ i _) (f.weight _ _ j _)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u,rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ px py => rw [map_add]; exact Submodule.add_mem _ px py
  | smul k x hx ih =>
    obtain ⟨l,hl⟩ := f.smul k
    rw [hl]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ih) (Submodule.smul_mem _ _ hx)

lemma contained (φ : K →ₐ[F] R) (p : y ∈ rect F x q d) :
    φ y ∈ Algebra.adjoin F ({φ x,φ q} : Set R) := by
  let B := Algebra.adjoin F ({φ x,φ q} : Set R)
  induction p using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    rw [pairPowers,map_mul,map_pow,map_pow]
    exact B.mul_mem (B.pow_mem (subset_adjoin (Or.inl rfl)) _)
      (B.pow_mem (subset_adjoin (Or.inr rfl)) _)
  | zero => rw [map_zero];exact B.zero_mem
  | add x y _ _ px py => rw [map_add];exact B.add_mem px py
  | smul k x _ ih => rw [map_smul];exact B.smul_mem ih _

#print axioms invariant
#print axioms contained
end
end SigmaSycamore

/-! Quadratic growth of the rectangle forces at least one transcendental residue. -/

namespace SigmaSycamore
noncomputable section
open Module SigmaContact
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Field R]
variable [Algebra F K] [Algebra F R]
variable {z t y x : K} {φ : K →ₐ[F] R} {D T Z : K →+ K}
variable {d : ℕ} {q : K}
open Algebra

theorem survival [CharZero R] (h : AlgebraicIndependent F (pair x q)) (f : Flow F D)
    (b : D x = 0) (e : D q=q) (v : φ t=0) (c : φ (D t)≠0)
    (o : ∀ d, ShortOrder φ t (7*d+1) (rect F x q d)) :
    Transcendental F (φ x) ∨ Transcendental F (φ q) := by
  by_contra! g
  let B := Algebra.adjoin F ({φ x,φ q} : Set R)
  have i : IsAlgebraic F (φ x) := not_not.mp g.1
  have j : IsAlgebraic F (φ q) := not_not.mp g.2
  have : FiniteDimensional F B :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (by simp) (by
      rintro _ (rfl|rfl)
      · exact i.isIntegral
      · exact j.isIntegral)
  let n := finrank F B.toSubmodule
  let d := 7*n
  have k := f.compare (U:=B.toSubmodule) (fun _ u => invariant f b e u)
    (fun _ u => contained φ u) (o d) v c
  rw [size h] at k
  change (7*n+1)^2 ≤ (7*(7*n)+1)*n at k
  nlinarith

#print axioms survival
end
end SigmaSycamore

/-! A transcendental residue at a balanced split transfers contact to every derivation preserving the coordinate ring. -/

namespace SigmaSycamore
noncomputable section
open Polynomial SigmaContact
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [IsDomain K] [Field R]
variable [Algebra F K] [Algebra F R]
variable {z t y x : K} {φ : K →ₐ[F] R} {D T Z : K →+ K}
variable [Algebra ℚ K] [CharZero R]
variable [CharZero F] {a q r : K} {s : F}

theorem consequence (w : Flow F D) (f : Flow F T)
    (p : D q=q) (s₀ : s≠0) (h : D r=s • r) (e : D a=(-2*(1+s)) • a)
    (z : Transcendental F (φ (source a q r)) ∨ Transcendental F (φ q))
    (o : φ (output a q r)=0) (d : φ (D (output a q r))=0) (m : output a q r ≠ 0)
    (l : ∀ v : Option (Option Unit) → K, ¬AlgebraicIndependent F v) :
    φ (T (output a q r)) = 0 := by
  have mt : ∃ t : K, φ t=0 ∧ φ (D t)≠0 := by
    by_contra! b
    obtain ⟨⟨Q,i⟩,⟨P,j⟩,⟨A,k⟩⟩ := SigmaYew.residues w p s₀ h e b o
    rcases z with u|u
    · have v : φ (source a q r) = algebraMap F R (source A Q P) := by
        simp only [source,map_mul,map_pow,i,j,k]
      rw [v] at u
      exact u (isAlgebraic_algebraMap (source A Q P))
    · rw [i] at u
      exact u (isAlgebraic_algebraMap Q)
  obtain ⟨t,b,c⟩ := mt
  exact z.elim (fun k => transfer w f k b c d o m l) (fun k => transfer w f k b c d o m l)

#print axioms consequence
end
end SigmaSycamore

/-! Constants of finite order at a moving place cannot vanish there. -/

namespace SigmaSycamore
noncomputable section
open Module SigmaContact
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Field R]
variable [Algebra F K] [Algebra F R]
variable {z t y x : K} {φ : K →ₐ[F] R} {D T Z : K →+ K}
variable {d : ℕ} {q : K}
open Algebra

lemma unit [CharZero R] (f : Flow F D) (u : φ t = 0) (v : φ (D t) ≠ 0)
    (m : D x = 0) (w : ∃ k : ℕ, ∃ a, φ a ≠ 0 ∧ x=a*t^k) : φ x ≠ 0 := by
  obtain ⟨k,a,h,r⟩ := w
  have b := f.detect u v h k
  rw [← r] at b
  cases k with
  | zero => exact b
  | succ k =>
    rw [Function.iterate_succ_apply,m,
      Function.iterate_fixed (map_zero D) k,map_zero] at b
    exact (b rfl).elim

#print axioms unit
end
end SigmaSycamore
