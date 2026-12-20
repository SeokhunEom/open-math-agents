import SigmaQuarticMarkFourth

/-! Separate a square part over the integers while retaining all large prime reductions. -/

namespace SigmaQuarticMark
noncomputable section
open Polynomial
open scoped Classical
variable {u v A T d : ℤ} {F G H B D : ℤ[X]}
local notation "Z₂" => ZMod 2

theorem split (F : ℤ[X]) (n : F≠0) :
    ∃ D B : ℤ[X], F=D^2*B ∧ SigmaPolyGraph.Separate B (derivative B) := by
  suffices t : ∀ k : ℕ,∀ P : ℤ[X],P≠0 → P.natDegree≤ k →
      ∃ D B : ℤ[X], P=D^2*B ∧ SigmaPolyGraph.Separate B (derivative B) from
    t F.natDegree F n le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro P m p
    by_cases s : SigmaPolyGraph.Separate P (derivative P)
    · exact ⟨1,P,by simp,s⟩
    unfold SigmaPolyGraph.Separate at s
    push Not at s
    obtain ⟨G,i,d,f,g⟩ := s
    obtain ⟨H,rfl⟩ := repeated i (Nat.pos_of_ne_zero g) d f
    have a := mul_ne_zero_iff.mp m
    rw [natDegree_mul a.1 a.2,natDegree_pow] at p
    obtain ⟨D,B,e,u⟩ := ih H.natDegree (by omega) H a.2 le_rfl
    exact ⟨G*D,B,by rw [e];ring,u⟩

variable {p : ℕ}

def good (N : ℕ) (G : ℤ[X]) :=
  ∀ q : ℕ, q.Prime → N< q → G.map (Int.castRingHom (ZMod q))≠0

lemma good.divides {N : ℕ} (a : good N F) (d : G ∣ F) : good N G := by
  intro q p c h
  have e := map_dvd (Int.castRingHom (ZMod q)) d
  rw [h,zero_dvd_iff] at e
  exact a q p c e

#print axioms split
#print axioms good.divides
end
end SigmaQuarticMark
