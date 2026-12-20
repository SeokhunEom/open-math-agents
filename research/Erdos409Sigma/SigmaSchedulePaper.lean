import SigmaFlankPaper
import SigmaRigidPathsAll

/-! A mark followed by three changes cannot be on one of the identified paths. -/

namespace SigmaSchedule
noncomputable section
open Finset Filter Polynomial SigmaTurning
open scoped Classical
variable {N B k n i j d q₀ a₀ q₁ a₁ : ℕ}
variable {q a : ℕ → ℕ} {A : Finset Frame}
open SigmaRigidPaths SigmaFlank
open SigmaAtlas (Bidegree Residues)
variable {D : Finset (Polynomial (ℤ[X]))} {Z : ℕ → Frame}

lemma lifted (m : Matches N k Z q a) : Fitted k q a := by
  obtain ⟨w,r,t⟩ := m
  exact ⟨_,_,t,fun i h => (r.nonlinear i h).record (w.fits i h)⟩

lemma early {J : Finset (ℕ × ℕ)} {L : Finset (ℕ → Frame)}
    (s : Three N k D J L) (n : 22≤ N) (u : 3≤ k) (w : Run N (k+2) q a)
    (e : ∀ i< k+2,a i%4=1) (g : Residues q) (m : ∀ i≤2,OnAny D (q i) (a i))
    (f : ThreeChanges k q) : ∃ i≤2,diff q a i ∈ J.image change := by
  obtain ⟨i,r,b⟩ := s q a w g m
  rcases b with v|⟨Z,_,h⟩
  · refine ⟨i,r,?_⟩
    rw [←change_eq w (by omega : i< k+2)]
    exact mem_image_of_mem _ v
  have v := lifted h
  exact (exclude n h.1.run (fun j z => e (i+j) (by omega)) v (inner f r)).elim

#print axioms lifted
#print axioms early
end
end SigmaSchedule

/-! The common list works with a mark on each of the first three rows. -/

namespace SigmaSchedule
noncomputable section
open Finset Filter Polynomial SigmaTurning
open scoped Classical
variable {N B k n i j d q₀ a₀ q₁ a₁ : ℕ}
variable {q a : ℕ → ℕ} {A : Finset Frame}
open SigmaRigidPaths SigmaFlank
open SigmaAtlas (Bidegree Residues)
variable {D : Finset (Polynomial (ℤ[X]))} {Z : ℕ → Frame}

theorem three (k n : ℕ) (u : 3≤ k) : ∀ᶠ N : ℕ in atTop,
    ∀ D : Finset (Polynomial (ℤ[X])),D.card^60≤ N → (∀ Y∈D,Bidegree n Y) →
    ∃ S : Finset (ℤ × ℤ),S.card^48≤ N^47 ∧
    ∀ q a,Run N (k+2) q a → (∀ i< k+2,a i%4=1) → Residues q →
      (∀ i≤2,OnAny D (q i) (a i)) → ThreeChanges k q → ∃ i≤2,diff q a i∈S := by
  filter_upwards [family k 5 n u (by decide),eventually_ge_atTop 22] with N y b
  intro D g d
  obtain ⟨_,J,_,_,a₁,_,_,s⟩ := y D g d
  exact ⟨J.image change,(Nat.pow_le_pow_left card_image_le 48).trans a₁,
    fun _ _ w e h m f => early s b u w e h m f⟩

#print axioms three
end
end SigmaSchedule
