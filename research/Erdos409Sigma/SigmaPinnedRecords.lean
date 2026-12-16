import SigmaPinnedDetermine

/-! Count any function of the first transition, with a single bound for each prescribed sequence of square-base shifts. -/

namespace SigmaPinned
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame Run Record start finish total Cubic)
open SigmaRigidPaths (Matches Rigid Seen charts invLine inverse Nonlinear)
variable {N K i j h : ℕ} {Z : ℕ → Frame} {q a : ℕ → ℕ}
variable {f : Frame} {F G : ℚ[X]} {c : ℚ}
variable {H : ℕ → ℤ}
open SigmaSieve (Chain)
open SigmaPivots (Marks Short Pins)
open SigmaAtlas (Bidegree ZeroAt Residues)
open SigmaRigidPaths (OnAny Three)
variable {L : Finset (ℕ → Frame)} {J : Finset (ℕ × ℕ)} {D : Finset (Polynomial (ℤ[X]))}

theorem records {α : Type} [DecidableEq α] [Nonempty α] (f : ℕ → ℕ → ℕ → ℕ → α) :
    ∀ᶠ N : ℕ in atTop,∀ H : ℕ → ℤ,∃ S : Finset α,S.card^96 ≤ N^95 ∧
    ∀ a q,Chain N 6 a q → Offsets 6 H q → f (q 0) (a 0) (q 1) (a 1) ∈ S := by
  filter_upwards [bases] with N w
  intro H
  have choice (x : ℕ) : ∃ y : α, ∀ a q,Chain N 6 a q → Offsets 6 H q → q 0=x →
      f (q 0) (a 0) (q 1) (a 1)=y := by
    by_cases d : ∃ a q,Chain N 6 a q ∧ Offsets 6 H q ∧ q 0=x
    · obtain ⟨b,r,g,v,z⟩ := d
      refine ⟨f (r 0) (b 0) (r 1) (b 1),?_⟩
      intro a q h u t
      have e := t.trans z.symm
      obtain ⟨i,j⟩ := unique h g u v e
      have k : q 1=r 1 := by
        have := u 1 (by decide)
        have := v 1 (by decide)
        omega
      rw [e,i,j,k]
    exact ⟨Classical.arbitrary _,fun a q h u t => False.elim (d ⟨a,q,h,u,t⟩)⟩
  choose p g using choice
  obtain ⟨S,c,l⟩ := w H
  exact ⟨S.image p,(Nat.pow_le_pow_left card_image_le _).trans c,
    fun a q h u => mem_image.mpr ⟨_,l _ _ h u,(g _ _ _ h u rfl).symm⟩⟩

theorem starts : ∀ᶠ N : ℕ in atTop,∀ H : ℕ → ℤ,∃ S : Finset (ℕ × ℕ),
    S.card^96 ≤ N^95 ∧ ∀ a q,Chain N 6 a q → Offsets 6 H q → (q 0,a 0) ∈ S :=
  records (fun q a _ _ => (q,a))

theorem gaps : ∀ᶠ N : ℕ in atTop,∀ H : ℕ → ℤ,∃ S : Finset (ℤ × ℤ),
    S.card^96 ≤ N^95 ∧ ∀ a q,Chain N 6 a q → Offsets 6 H q →
      ((q 1:ℤ)-q 0,(a 1:ℤ)-a 0) ∈ S :=
  records (fun q a r b => ((r:ℤ)-q,(b:ℤ)-a))

#print axioms records
#print axioms starts
#print axioms gaps
end
end SigmaPinned
