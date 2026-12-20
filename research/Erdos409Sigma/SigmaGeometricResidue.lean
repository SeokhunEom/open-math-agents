import SigmaGeometricTransfer

/-! A geometric sum unit modulo a fixed factor forces the derivative into the same residue kernel. -/

namespace SigmaGeometric
noncomputable section
open scoped Classical PowerSeries
open PowerSeries
variable {F R E : Type} [Field F] [CommRing R] [Algebra F R] [Field E] [CharZero E]
variable {D : Derivation F R R} {V : Submodule F R} [FiniteDimensional F V]
variable {x a y b : R} {n : ℕ}

theorem fractionResidue [IsAlgClosed E] (S L : Type) [CommRing S] [IsDomain S] [Algebra E S]
    [Field L] [Algebra E L] [Algebra S L] [IsScalarTower E S L] [IsFractionRing S L]
    (d : Derivation E S S) (f : R →+* S)
    (c : ∀ c : F,∃ u : E,f (algebraMap F R c)=algebraMap E S u) (i : ∀ z,d (f z)=f (D z))
    (v : ∀ x∈V,D x∈V) (k : x∈V) (w : a∈V) (t : 2<n)
    (h : a*(∑ i ∈ Finset.range n,x^i)=1+b*y^2) (p : f y=0) :
    f (D x)=0 := by
  let I := algebraMap S L
  let B : Derivation E L L := extend d
  let j := I.comp f
  have m : ∀ r : F,∃ u : E,j (algebraMap F R r)=algebraMap E L u := by
    intro r
    obtain ⟨u,z⟩ := c r
    exact ⟨u,(congrArg I z).trans (IsScalarTower.algebraMap_apply E S L u).symm⟩
  have e : ∀ z,B (j z)=j (D z) := fun z =>
    (extend_at (K:=L) d (f z)).trans (congrArg I (i z))
  have g := specialize j m e v k w t h (by simp [j,p])
  exact (IsFractionRing.to_map_eq_zero_iff (R:=S) (K:=L)).mp g

theorem closedResidue [IsAlgClosed E] (L : Type) [Field L] [Algebra E L]
    [Algebra E⟦X⟧ L] [IsScalarTower E E⟦X⟧ L] [IsFractionRing E⟦X⟧ L] (f : R →+* E) (v : ∀ x∈V,D x∈V)
    (k : x∈V) (w : a∈V) (t : 2< n)
    (h : a*(∑ i ∈ Finset.range n,x^i)=1+b*y^2) (p : f y=0) (r : D y=0) :
    f (D x)=0 := by
  have m : ∀ c : F,∃ d : E,lift D f (algebraMap F R c)=algebraMap E E⟦X⟧ d := by
    intro c
    refine ⟨f (algebraMap F R c),?_⟩
    change taylor D f _ = _
    rw [atConstant D f (D.map_algebraMap c),PowerSeries.algebraMap_apply,Algebra.algebraMap_self_apply]
  have q := fractionResidue E⟦X⟧ L derivative (lift D f) m (fun z => shiftedTaylor D f z)
    v k w t h (vanishes D f r p)
  rw [←start D f (D x),show taylor D f (D x)=0 from q,map_zero]

theorem residue (f : R →+* E) (v : ∀ x∈V,D x∈V)
    (k : x∈V) (w : a∈V) (t : 2< n)
    (h : a*(∑ i ∈ Finset.range n,x^i)=1+b*y^2) (p : f y=0) (r : D y=0) :
    f (D x)=0 := by
  let I := algebraMap E (AlgebraicClosure E)
  exact (map_eq_zero_iff I I.injective).mp
    (closedResidue (FractionRing (AlgebraicClosure E)⟦X⟧) (I.comp f) v k w t h (by simp [p]) r)

#print axioms fractionResidue
#print axioms closedResidue
#print axioms residue
end
end SigmaGeometric
