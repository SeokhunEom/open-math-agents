import SigmaPinnedPacket

/-! With all six shifts prescribed, three common equations cover the first three positions. -/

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

def RowsAt (N : ℕ) (H : ℕ → ℤ) (D : Finset (Polynomial (ℤ[X]))) :=
  ∀ a q, Chain N 6 a q → Offsets 6 H q → ∀ i ≤ 2,OnAny D (q i) (a i)

theorem curves : ∃ n : ℕ,∀ᶠ N : ℕ in atTop,∀ H : ℕ → ℤ,
    ∃ D : Finset (Polynomial (ℤ[X])),D.card ≤ 3 ∧ (∀ Y ∈ D,Bidegree n Y) ∧ RowsAt N H D := by
  obtain ⟨n,T,h⟩ := SigmaPivots.integral
  refine ⟨n,?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop 3] with N t p
  intro H
  by_cases b : ∃ a q, Chain N 6 a q ∧ Offsets 6 H q
  · obtain ⟨a,q,e,w⟩ := b
    have l (i : Fin 3) := h N t _ (short (part_chain e (by omega : i.val ≤ 2)) p)
    choose Y d m using l
    refine ⟨univ.image Y,card_image_le.trans (by simp),?_,?_⟩
    · intro v y
      obtain ⟨i,_,rfl⟩ := mem_image.mp y
      exact d _
    intro a' q' g u i z
    let j : Fin 3 := ⟨i,by omega⟩
    refine ⟨Y j,mem_image_of_mem _ (mem_univ _),?_⟩
    exact m j _ _ (part_chain g z) (pins (w.part z) (u.part z))
  exact ⟨∅,by simp,by simp,fun a q l k => False.elim (b ⟨a,q,l,k⟩)⟩

#print axioms curves
end
end SigmaPinned
