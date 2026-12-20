import SigmaKeelCost

/-! Translation preserves a prime factor plan when the sign point is translated back. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}
open SigmaHeavy (Rough)
open SigmaFoam (Trace Segment path path_zero path_succ up)
variable {Y : ℕ → ℕ} {B₀ M a y : ℕ}

lemma orient (h : Oriented (t+z) P) : Oriented t (taylor z P) := by
  refine ⟨(MulEquiv.prime_iff (taylorEquiv z)).mpr h.1,?_⟩
  rw [taylor_eval]
  exact h.2

lemma transfer (h : Plan (t+z) A Q R) : Plan t (taylor z A) (taylor z Q) (taylor z R) := by
  refine ⟨orient h.a,orient h.q,?_,(taylor_injective z).ne h.aq,(taylor_injective z).ne h.ar⟩
  rcases h.rr with r|r
  · exact .inl (by rw [r,taylor_one,C_1])
  exact .inr (orient r)

lemma move_geom (z : ℤ) (Q : ℤ[X]) (k : ℕ) : taylor z (geom Q k)=geom (taylor z Q) k := by
  induction k with
  | zero => rw [geom,geom,taylor_one,C_1]
  | succ k ih => rw [geom,map_add,taylor_mul,ih,taylor_one,C_1,geom]

#print axioms orient
#print axioms transfer
#print axioms move_geom
end
end SigmaKeel
