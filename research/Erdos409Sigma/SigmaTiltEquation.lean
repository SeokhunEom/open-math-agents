import SigmaTiltPack

/-! Dependence of eighteen layers yields one low-degree equation in the new direction. -/

namespace SigmaTilt
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {K L S : Type} [Field K] [Field L] [CommRing S]
open SigmaSurfaceDegree (Tile Index fst snd total together)
variable {m : ℕ}

def entry (w : Bool → S) (z : S) (s : Index m) : S :=
  z^s.1.val * (w true^fst s.2 * w false^snd s.2)

lemma pack_eval (v : K →+* S) (w : Bool → S) (z : S) (c : Index m → K) :
    put v w z (pack c)=∑ s,v (c s)*entry w z s := by
  rw [pack,map_sum,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [part,map_sum,map_sum]
  apply sum_congr rfl
  intro t _
  rw [put_term,left,right]
  unfold entry
  dsimp only
  ac_rfl

lemma equation [Algebra K L] (w : Bool → L) (z : L)
    (h : ¬LinearIndependent K (entry (m:=m) w z)) :
    ∃ p : Form K,p≠0 ∧ p.natDegree ≤ 17 ∧ put (algebraMap K L) w z p=0 := by
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨c,t,e⟩ := h
  refine ⟨pack c,pack_ne_zero c e,pack_limit _,?_⟩
  rw [pack_eval]
  simpa only [Algebra.smul_def] using t

#print axioms pack_eval
#print axioms equation
end
end SigmaTilt
