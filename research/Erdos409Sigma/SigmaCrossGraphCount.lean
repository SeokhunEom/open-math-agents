import SigmaCrossSizes

/-! Quadratic and cubic cofactor graphs cost fewer than a linear number of bases. -/

namespace SigmaCross
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Next Chain)
open SigmaTall (limit limit_spec high high_spec high_le)
variable {e d m n N M i j a q r b B x z h : ℕ}
variable {A Q : ℕ → ℕ} {S T : Finset ℕ}
open Polynomial
open SigmaRigidPaths (Seen Matches charts)
open SigmaTurning (Frame total)
variable {P : ℚ[X]} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}

def charts_ok (e N n : ℕ) := ∀ P : ℚ[X],P.natDegree=n →
  ∃ S : Finset ℕ,S.card ≤ limit (2*e) N ∧
    ∀ q a : ℕ,q ≤ N^2 → P.eval (q:ℚ)=(a:ℚ) → a≤ceiling e N n → q∈S

lemma charts_bound (v : 0<e) (l : 2≤n) (h : n≤3) :
    ∀ᶠ N : ℕ in atTop,charts_ok e N n := by
  filter_upwards [SigmaLattice.intervals n 2 (2*e) (by omega) (by omega),
    eventually_gt_atTop 0] with N g p
  have w : 0 < ceiling e N n :=
    (ceiling_spec (a:=1) v).mpr (by rw [one_pow];exact pow_pos p _)
  intro P b
  obtain ⟨S,k,u⟩ := g P b 0 (ceiling e N n) w
  refine ⟨S,?_,fun x y r f a => u x y r f (by omega) (by omega)⟩
  rw [limit_spec (by omega)]
  apply SigmaPrefixList.relax p (m:=n*(2*e)) (by nlinarith) _ (by positivity)
  apply k.trans
  rw [mul_comm 2 e,pow_mul (ceiling e N n)]
  apply (Nat.mul_le_mul_left N (Nat.pow_le_pow_left ((ceiling_spec v).mp le_rfl) 2)).trans
  rw [←pow_mul,←pow_succ']
  apply Nat.pow_le_pow_right p
  rw [←mul_assoc]
  have : 0 < n*e := by positivity
  omega

#print axioms charts_bound
end
end SigmaCross
