import SigmaPinnedFew

/-! Three potential starting indices and one common path list suffice to control the first base. -/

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

theorem catalogue (J : Finset (ℕ × ℕ)) (L : Finset (ℕ → Frame)) (H : ℕ → ℤ) :
    ∃ S : Finset ℕ,S.card ≤ J.card+2*L.card ∧
    ∀ N q a, (q 0,a 0) ∈ J ∨ Seen N 4 L q a →
      (∀ i ≤ 4,Odd (q i)) → Offsets 4 H q → q 0 ∈ S := by
  choose f c w using fun Z => few Z H
  refine ⟨J.image Prod.fst ∪ L.biUnion f,?_,?_⟩
  · apply (card_union_le ..).trans
    apply Nat.add_le_add card_image_le
    exact card_biUnion_le.trans ((sum_le_sum (fun i _ => c i)).trans (by
      simp [mul_comm]))
  intro N q a e o l
  rcases e with p|⟨Z,g,r⟩
  · exact mem_union_left _ (mem_image.mpr ⟨_,p,rfl⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨Z,g,w Z N q a r o l⟩)

def delta (H : ℕ → ℤ) (i j : ℕ) := H (i+j)-H i
def part {R : Type} (q : ℕ → R) (i j : ℕ) := q (i+j)

lemma Offsets.part (e : Offsets 6 H q) (b : i ≤ 2) :
    Offsets 4 (delta H i) (SigmaPinned.part q i) := by
  intro j w
  simp only [SigmaPinned.part,add_zero,delta]
  rw [e (i+j) (by omega),e i (by omega)]
  ring

#print axioms catalogue
#print axioms Offsets.part
end
end SigmaPinned
