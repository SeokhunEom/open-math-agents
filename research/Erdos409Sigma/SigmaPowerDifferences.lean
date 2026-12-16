import SigmaPowerPacking

/-! The first difference alone has a common power saving list in the enlarged cubic range. The elementary map is from the author's fixed curve reduction. -/

namespace SigmaPowerStarts
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaPairTarget (unique_pair)
open SigmaPowerFamily (Family Bound)
variable {d m N X T b k i j L : ℕ} {a q r c : ℕ → ℕ}
variable {Q A : ℕ → ℕ → ℕ} {S : Finset ℕ}

lemma exceptional (B : Finset (ℕ × ℕ)) :
    ∃ E : Finset (ℤ × ℤ), E.card ≤ B.card ∧
      ∀ q a v b : ℕ, (q,a) ∈ B → v.Prime → b.Prime → b*v^2+1=(a+1)*(q^2+q+1) →
        ((v:ℤ)-q,(b:ℤ)-a) ∈ E := by
  let nextPair (z y : ℕ × ℕ) := y.1.Prime ∧ y.2*y.1^2+1=(z.2+1)*(z.1^2+z.1+1)
  let f (z : ℕ × ℕ) : ℤ × ℤ :=
    if h : ∃ y, nextPair z y then ((h.choose.1:ℤ)-z.1,(h.choose.2:ℤ)-z.2) else (0,0)
  refine ⟨B.image f,card_image_le,?_⟩
  intro q a v b u p r t
  refine mem_image.mpr ⟨(q,a),u,?_⟩
  unfold f
  split
  · rename_i h
    obtain ⟨l,m⟩ := unique_pair p r h.choose_spec.1
      (Nat.add_right_cancel (h.choose_spec.2.trans t.symm))
    rw [l,m]
  · rename_i h
    exact (h ⟨(v,b),p,t⟩).elim

theorem differences : ∃ e k M : ℕ,0<e ∧ 0<k ∧ ∀ N≥M,
    ∃ U : Finset (ℤ × ℤ), U.card^(k+1)≤N^k ∧
    ∀ a q : ℕ → ℕ,Chain N 6 a q → (a 0*q 0^2)^e≤N^(3*e+1) →
      ((q 1:ℤ)-q 0,(a 1:ℤ)-a 0)∈U := by
  obtain ⟨e,k,M,p,r,g⟩ := starts
  refine ⟨e,k,M,p,r,?_⟩
  intro N h
  obtain ⟨V,v,x⟩ := g N h
  obtain ⟨U,u,y⟩ := exceptional V
  refine ⟨U,(Nat.pow_le_pow_left u _).trans v,?_⟩
  intro a q w b
  have j := w.1 1 (by decide)
  exact y _ _ _ _ (x a q w b) j.2.1 j.1 (w.2 0 (by decide))

#print axioms exceptional
#print axioms differences
end
end SigmaPowerStarts
