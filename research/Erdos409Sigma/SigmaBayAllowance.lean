import SigmaBaySlow

/-! A whole interval with entries below twice the starting value has a common balance cutoff. -/

namespace SigmaBay
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
open SigmaGaps (Population first pos cut)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample Shape Possible)
open SigmaHeavy (Rough)
open SigmaFoam (Segment)
variable {u : Ultrafilter ℕ} {V H K W p x a b y z h m E G : ℕ → ℕ}
variable {k n d j : ℕ} {l : Tendsto V u atTop}
variable {I : Type} {c : ℕ → I}
variable {P : ℕ → Prop}
open SigmaQuota (degree degree_pos)
variable {T R B X : ℕ}

lemma allowance (b : 1≤ T) (d : (4*X)^degree≤ T^(5*degree+1)) :
    ∃ B,B^degree≤ T^(degree+1) ∧ 2*X≤ B*T^4 := by
  by_cases h : T^4≤2*X
  · let B := 2*X/T^4+1
    refine ⟨B,?_,(Nat.div_lt_iff_lt_mul (by positivity : 0< T^4)).mp
      (Nat.lt_succ_self _) |>.le⟩
    have v : B*T^4≤4*X := by
      unfold B
      rw [add_mul,one_mul]
      have := Nat.div_mul_le_self (2*X) (T^4)
      omega
    apply Nat.le_of_mul_le_mul_right _ (show 0<(T^4)^degree by positivity)
    rw [←mul_pow,←pow_mul,←pow_add,show degree+1+4*degree=5*degree+1 by omega]
    exact (Nat.pow_le_pow_left v _).trans d
  exact ⟨1,by rw [one_pow];exact one_le_pow₀ b,by rw [one_mul];omega⟩

lemma lower (s : Sample u x V H K p) : ∀ᶠ i in u,V i^5≤ x (p i) := by
  filter_upwards [s.runs] with i h
  obtain ⟨a,q,r,_,_,_,_,_,_,_,_,_,v,_,w,_,y,_,z⟩ := h.triple
  rw [z,show V i^5=V i*(V i*V i)^2 by ring]
  exact Nat.mul_le_mul v.le (Nat.pow_le_pow_left (Nat.mul_le_mul w.le y.le) _)

#print axioms allowance
#print axioms lower
end
end SigmaBay
