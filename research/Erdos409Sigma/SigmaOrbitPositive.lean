import SigmaOrbitDirection

/-! The spectral obstruction excludes a positive leading weight in any grading of the large coordinate. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
open SigmaWeight (stable)
variable {L : SigmaWeight.Bracket F K}
variable [IsAlgClosed F] [FiniteDimensional F V] [FiniteDimensional F W]

lemma positive (d : Action L V W) (m : a∈V) (k : b∈V) (u : x∈W)
    (e : b*(L.act a x)^2=a*x^2+(3*a-4)) (n : ∀ s : F,b≠s • a)
    (a₁ : a≠0) (l : Head (L.act a) o x p v) (t : Head (L.act a) o b q w)
    (j : 0 < o p) : False := by
  have h : L.act a (3*a-4)=0 := by
    rw [map_sub,Derivation.leibniz,L.self,numeral _ 3,numeral _ 4]
    simp
  obtain ⟨z,g,c⟩ := leading (L.self _) a₁ h e l t j
  have i : p≠0 := fun f => by rw [f,map_zero] at j; exact lt_irrefl _ j
  have eq := scale (L.self _) g c l.member l.ne i
  have b' := t.rest
  rw [z,map_zero,eq] at b'
  exact transverse d m k u e b' (n _) (inv_ne_zero (pow_ne_zero _ i))

theorem nilpotent (d : Action L V W) (m : a∈V) (k : b∈V) (u : x∈W)
    (e : b*(L.act a x)^2=a*x^2+(3*a-4)) (n : ∀ s : F,b≠s • a)
    (a₁ : a≠0) : x∈part (L.act a) 0 := by
  by_cases z : x=0
  · rw [z]; exact Submodule.zero_mem _
  have nb : b≠0 := by simpa using n 0
  obtain ⟨c⟩ := packet (d.high _ m) u
  obtain ⟨f⟩ := packet (d.low _ m) k
  obtain ⟨o,s⟩ := grading (insert 0 (c.support ∪ f.support))
  have i : Set.InjOn o c.support := s.mono fun _ h =>
    mem_insert_of_mem (mem_union_left _ h)
  have j : Set.InjOn o f.support := s.mono fun _ h =>
    mem_insert_of_mem (mem_union_right _ h)
  obtain ⟨p,hp,r,l⟩ := c.big z i
  obtain ⟨_,_,g,_⟩ := f.big nb j
  obtain ⟨q,hq,t,v⟩ := c.small z i
  obtain ⟨_,_,w,_⟩ := f.small nb j
  have upper := not_lt.mp (positive d m k u e n a₁ r g)
  have low := not_lt.mp (positive d m k u e n a₁ t w)
  change -(o q) ≤ 0 at low
  have zero (y) (hy : y ∈ c.support) : y=0 := by
    apply s (mem_insert_of_mem (mem_union_left _ hy)) (mem_insert_self _ _)
    rw [map_zero]
    linarith [l y hy,v y hy]
  rw [c.only hp (fun y hy => (zero _ hy).trans (zero _ hp).symm)]
  exact (zero _ hp) ▸ r.member

#print axioms positive
#print axioms nilpotent
end
end SigmaOrbit
