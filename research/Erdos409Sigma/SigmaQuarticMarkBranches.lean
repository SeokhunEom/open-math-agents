import SigmaQuarticMarkStep

/-! Separate repeated fourth powers from the mixed two-step case. -/

namespace SigmaQuarticMark
noncomputable section
open Finset Filter
open scoped Classical
open SigmaTables (Broad input constants)
open SigmaGenericPair (pair variableAt)
open SigmaOrbit (boundedHeight)
open SigmaLookup (rate)
variable {u : Ultrafilter ℕ} {N X T : ℕ → ℕ}
open SigmaDenominators
open SigmaUltralog (log_nat)
open SigmaBridge (Fit Path)
variable {A Q : ℕ → ℕ} {n x t q a y b : ℕ} {l : Tendsto N u atTop}

lemma lower (p : 0< n) (h : x^5≤ n^6) : x^4≤ n^5 := by
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ)≠0) (Nat.zero_le _)
  rw [←pow_mul,mul_comm 4,pow_mul]
  exact (Nat.pow_le_pow_left h 4).trans (by
    rw [←pow_mul,←pow_mul];exact Nat.pow_le_pow_right p (by decide))

lemma Step.same (h : Step n x t a q) (p : 0< n) (i : x^5≤ n^6) (j : t^5≤ n^6)
    (c : q^2∣a) : ∃ b, SigmaFourth.Step n t x (q*q) b := by
  obtain ⟨b,e⟩ := c
  have g : 0< b := by
    have w := h.pos
    rw [e] at w
    exact Nat.pos_of_mul_pos_left w
  refine ⟨b,h.top,h.base,g,?_,h.high.trans_le (Nat.le_mul_of_pos_right _ h.prime.pos),?_,?_,?_⟩
  · intro M r w
    have z := (h.prime.coprime_iff_not_dvd.mpr
      (fun d => (w.trans_lt h.high).not_ge (Nat.le_of_dvd r d))).symm
    exact z.mul_right z
  · apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ)≠0) (Nat.zero_le _)
    rw [←pow_mul]
    exact j.trans (Nat.pow_le_pow_right p (by decide))
  · apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ)≠0) (Nat.zero_le _)
    rw [←pow_mul]
    exact i.trans (Nat.pow_le_pow_right p (by decide))
  rw [←h.eq,e]
  ring

lemma Step.different (h : Step n x t a q) (p : 256≤ n) (i : x^5≤ n^6) (j : t^5≤ n^6)
    (c : ¬q^2∣a) : ∃ y b, Fit n ⟨x,t,q,a,y,b⟩ := by
  obtain ⟨r,_,w,b,y,bp,z,u,_,e⟩ := h.next.resolve_left c
  have n' : 0< n := by omega
  refine ⟨y,b,⟨by change 3*8+1≤ n;omega,p,h.prime,r,z,bp,w,h.high,u,
    h.cap.trans (Nat.pow_le_pow_right n' (by decide)),?_⟩,h.top,h.base,lower n' i,
      lower n' j,h.eq⟩
  change b*y^2=SigmaRank.nextVal q a
  exact Nat.add_right_cancel (e.trans (by unfold SigmaRank.nextVal;ring))

#print axioms lower
#print axioms Step.same
#print axioms Step.different
end
end SigmaQuarticMark
