import SigmaGeometricUnits
import SigmaGeometricProduct

/-! A specialization intertwining two derivatives preserves local finiteness. -/

namespace SigmaGeometric
noncomputable section
open scoped Classical
open SigmaOrbit
variable {F R E L : Type} [Field F] [CommRing R] [Algebra F R] [Field E] [IsAlgClosed E]
variable [Field L] [Algebra E L]
variable {D : Derivation F R R} {B : Derivation E L L} {V : Submodule F R} [FiniteDimensional F V]
variable {x a y b : R} {n : ℕ}

lemma transfer (j : R →+* L)
    (m : ∀ c : F,∃ d : E,j (algebraMap F R c)=algebraMap E L d)
    (e : ∀ x,B (j x)=j (D x)) (v : ∀ x∈V,D x∈V) (k : x∈V) :
    j x∈pool B := by
  obtain ⟨S,s,h⟩ := Submodule.fg_def.mp ((Submodule.fg_iff_finiteDimensional V).mpr inferInstance)
  let W := Submodule.span E (j '' S)
  have : FiniteDimensional E W := FiniteDimensional.span_of_finite E (s.image _)
  have into : ∀ z∈V,j z∈W := by
    intro z l
    rw [←h] at l
    induction l using Submodule.span_induction with
    | mem z l => exact Submodule.subset_span ⟨_,l,rfl⟩
    | zero => rw [map_zero]; exact W.zero_mem
    | add z w _ _ p q => rw [map_add]; exact W.add_mem p q
    | smul c z _ p =>
      obtain ⟨d,r⟩ := m c
      rw [Algebra.smul_def,map_mul,r,←Algebra.smul_def]
      exact W.smul_mem _ p
  refine contains ?_ (into x k)
  intro z l
  induction l using Submodule.span_induction with
  | mem z l =>
    obtain ⟨t,p,rfl⟩ := l
    rw [e]
    exact into _ (v t (h ▸ Submodule.subset_span p))
  | zero => rw [map_zero]; exact W.zero_mem
  | add z w _ _ p q => rw [map_add]; exact W.add_mem p q
  | smul c z _ p => rw [Derivation.map_smul]; exact W.smul_mem _ p

theorem specialize [CharZero E] (j : R →+* L)
    (m : ∀ c : F,∃ d : E,j (algebraMap F R c)=algebraMap E L d)
    (e : ∀ x,B (j x)=j (D x)) (v : ∀ x∈V,D x∈V)
    (k : x∈V) (w : a∈V) (t : 2< n)
    (h : a*(∑ i ∈ Finset.range n,x^i)=1+b*y^2) (p : j y=0) :
    j (D x)=0 := by
  rw [←e]
  refine invariant t (transfer j m e v k) (transfer j m e v w) ?_
  simpa only [map_mul,map_sum,map_pow,map_add,map_one,p,zero_pow (by decide : 2≠0),
    mul_zero,add_zero] using congrArg j h

#print axioms transfer
#print axioms specialize
end
end SigmaGeometric
