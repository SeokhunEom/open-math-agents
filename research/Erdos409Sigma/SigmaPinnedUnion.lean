import SigmaPinnedCurves

/-! Collect the possible first bases by undoing the known shift from any one of the three marked positions. -/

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

theorem cover (n : 3 ≤ N) (t : Three N 4 D J L) (d : RowsAt N H D) :
    ∃ S : Finset ℕ,S.card ≤ 3*(J.card+2*L.card) ∧
      ∀ a q,Chain N 6 a q → Offsets 6 H q → q 0 ∈ S := by
  choose T c w using fun j => catalogue J L (delta H j)
  let f (j : ℕ) := (T j).image (fun u : ℕ => ((u:ℤ)-H j).toNat)
  refine ⟨(range 3).biUnion f,?_,?_⟩
  · have z (j : ℕ) : (f j).card ≤ J.card+2*L.card := card_image_le.trans (c j)
    exact card_biUnion_le.trans ((sum_le_sum fun j _ => z j).trans (by simp))
  intro a q h v
  have r : Residues q := ⟨(h.1 1 (by decide)).2.2.2.2.1,(h.1 2 (by decide)).2.2.2.2.1⟩
  obtain ⟨i,b,g⟩ := t q a (run h) r (d a q h v)
  have u : q i ∈ T i :=
    w i N (part q i) (part a i) g (fun j _ => odd (i:=i+j) (q:=q) h n (by omega)) (v.part b)
  exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_image.mpr ⟨_,u,
    by rw [v i (by omega),add_sub_cancel_right,Int.toNat_natCast]⟩⟩

#print axioms cover
end
end SigmaPinned
