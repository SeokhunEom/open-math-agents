import SigmaTiltGrid

/-! One primitive relation inherits all the directional bounds. -/

namespace SigmaTilt
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {K L S : Type} [Field K] [Field L] [CommRing S]

theorem bounded [CharZero K] (v : K →+* L) (w : Bool → L) (z : L) {d : ℕ}
    (i : ∀ p : Plane K, MvPolynomial.eval₂Hom v w p=0 → p=0)
    (h : ∀ s : Bool → ℕ,∃ f : Form K,f≠0 ∧ f.natDegree ≤ d ∧
      put v (fun b => w b+v (s b)*z) z f=0) :
    ∃ f : Form K,f≠0 ∧ put v w z f=0 ∧ (inflate f).natDegree ≤ d := by
  have t (s : Bool → ℕ) : ∃ f : Form K,f≠0 ∧ f.natDegree ≤ d ∧
      put v w z (tilt (fun b => (s b : K)) f)=0 := by
    obtain ⟨f,k,l,e⟩ := h s
    exact ⟨f,k,l,by rw [←RingHom.comp_apply,tilt_put];exact e⟩
  obtain ⟨f,k,_,e⟩ := t 0
  obtain ⟨p,g,r,u⟩ := SigmaPrimitive.principal (φ:=put v w z)
    (by intro x;rw [put_C];apply i) ⟨_,tilt_ne_zero _ k,e⟩
  refine ⟨p,g,r,grid p ?_⟩
  intro s
  obtain ⟨q,a,b,c⟩ := t s
  have v' := map_dvd (tilt (-(fun b => (s b : K)))) (u _ c)
  rw [undo] at v'
  exact (natDegree_le_of_dvd v' a).trans b

#print axioms bounded
end
end SigmaTilt
