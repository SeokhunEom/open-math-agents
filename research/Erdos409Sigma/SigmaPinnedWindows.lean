import SigmaPinnedRecords

/-! The short window bound with elementary hypotheses and a uniform threshold. -/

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

theorem windows :
    ∃ T : ℕ, ∀ N ≥ T, ∀ H : ℕ → ℤ, ∃ S : Finset (ℤ × ℤ), S.card^96 ≤ N^95 ∧
      ∀ a q : ℕ → ℕ,
      (∀ i ≤ 6, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →
      (∀ i < 6, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →
      (∀ t ≤ 6, (q t:ℤ) = (q 0:ℤ) + H t) →
        ((q 1:ℤ)-q 0, (a 1:ℤ)-a 0) ∈ S := by
  obtain ⟨T,w⟩ := eventually_atTop.1 gaps
  refine ⟨T,fun n hn H => ?_⟩
  obtain ⟨S,c,h⟩ := w n hn H
  exact ⟨S,c,fun a q p g => h a q ⟨p,g⟩⟩

#print axioms windows
end
end SigmaPinned
