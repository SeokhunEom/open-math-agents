import SigmaQuarticMarkSieve

/-! An estimate for all large prime squares in a degree five squarefree polynomial on a short interval. -/

namespace SigmaQuarticMark
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaPolyGraph (Small Separate cost Captures Critical Mark)
variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

lemma nonconstant (s : good N G) (h : Mark G N i) : 0< G.natDegree := by
  by_contra! l
  obtain ⟨_,r,p,k,f⟩ := h
  have z := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero l)
  rw [z,eval_C] at f
  apply s r p k
  rw [z,map_C]
  have t : (G.coeff 0 : ZMod r)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    (Int.natCast_dvd.mpr (dvd_trans (dvd_pow_self _ (by decide : 2≠0)) f))
  change C (G.coeff 0 : ZMod r)=0
  rw [t,map_zero]

structure Level (Y : ℕ) : Prop where
  high : 5≤ Y
  test : One (Y^24) 5 (16+5*5) 4

def Hit (Y : ℕ) (G : ℤ[X]) (i : ℕ) :=
  0< i ∧ i≤ Y^30 ∧ (G.eval (i:ℤ)).natAbs ≤ (Y^24)^16 ∧ Mark G (Y^24) i

variable {Y : ℕ}

lemma Level.pos (a : Level Y) : 0< Y := lt_of_lt_of_le (by decide) a.high

lemma Level.level (a : Level Y) : 2≤ Y^24 :=
  (show 2≤ Y from le_trans (by decide) a.high).trans (Nat.le_self_pow (by decide) _)

lemma Level.rise (a : Level Y) (i : ℕ) (h : i ≤ Y^30) : i ≤ (Y^24)^2 := by
  rw [←pow_mul]
  exact h.trans (Nat.pow_le_pow_right a.pos (by decide))

lemma hits (a : Level Y) (m : good (Y^24) G) (u : Separate G (derivative G))
    (g : G.natDegree≤5) (s : ∀ i∈S, Hit Y G i) : S.card≤ Y^6*(Y^6+1) := by
  by_cases b : S.card≤5
  · exact (b.trans a.high).trans ((Nat.le_self_pow (by decide : 6≠0) _).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
  obtain ⟨i,j⟩ := card_pos.mp (show 0< S.card by omega)
  have p := nonconstant m (s _ j).2.2.2
  have small := SigmaPolyGraph.interpolate (F:=G) 5 a.level (lt_of_not_ge b) g
    (k:=16) (fun i hi => ⟨a.rise i (s i hi).2.1,(s i hi).2.2.1⟩)
  let U := range (Y^6+1)
  have t : ∀ i∈S,i/Y^24∈U := by
    intro i hi
    rw [show U=range _ from rfl,mem_range,Nat.lt_succ_iff]
    apply Nat.le_of_mul_le_mul_right _ (pow_pos a.pos 24)
    rw [←pow_add]
    exact (Nat.div_mul_le_self _ _).trans (s i hi).2.1
  rw [show Y^6*(Y^6+1)=Y^6*U.card by simp [U]]
  apply card_le_mul_card_image_of_maps_to (f:=fun i => i/Y^24) t
  intro k _
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (Nat.zero_le _)
  rw [←pow_mul]
  apply a.test G m u p g small (k*Y^24)
  intro h hh
  obtain ⟨y,z⟩ := mem_filter.mp hh
  subst k
  have v := Nat.mod_add_div h (Y^24)
  rw [mul_comm] at v
  have r := Nat.mod_lt h (pow_pos a.pos 24)
  exact ⟨Nat.div_mul_le_self _ _,by omega,(s h y).1,a.rise h (s h y).2.1,(s h y).2.2.2⟩

#print axioms nonconstant
#print axioms Level.pos
#print axioms Level.level
#print axioms Level.rise
#print axioms hits
end
end SigmaQuarticMark
