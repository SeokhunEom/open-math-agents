import SigmaParcelLetter

/-! The least admissible normalized height is also an eventual lower bound up to any positive error. -/

namespace SigmaParcel
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaLookup (rate rate_top)
open Real (log)
variable {u : Ultrafilter ℕ} {M : ℕ → ℕ} {l : Tendsto M u atTop}
variable {n k m j : ℕ} {ε δ C : ℝ}

variable {R : U u → Prop} {x : U u}

def available (M : ℕ → ℕ) (R : U u → Prop) : Set ℝ :=
  {c | 0≤ c ∧ ∃ x,R x ∧ ∀ᶠ j in u,height (x.rep j)≤ c*rate M j}

def price (M : ℕ → ℕ) (R : U u → Prop) := sInf (available M R)

lemma nonneg (h : (available M R).Nonempty) : 0≤ price M R :=
  le_csInf h fun _ p => p.1

lemma minimum (g : R x) (e : 0<ε) :
    ∀ᶠ j in u,(price M R-ε)*rate M j≤ height (x.rep j) := by
  by_contra a
  have h := (Ultrafilter.eventually_not.mpr a).mono fun j p => lt_of_not_ge p
  obtain ⟨j,w⟩ := h.exists
  have pos : 0< price M R-ε :=
    pos_of_mul_pos_left ((height_nonneg _).trans_lt w)
      (show 0≤ rate M j from Real.log_natCast_nonneg _)
  have b : BddBelow (available M R) := ⟨0,fun _ v => v.1⟩
  have t : price M R≤ price M R-ε :=
    csInf_le b ⟨pos.le,x,g,h.mono fun _ v => v.le⟩
  exact (sub_lt_self _ e).not_ge t

lemma choose_low (h : (available M R).Nonempty) (e : 0<ε) :
    ∃ x,R x ∧ ∀ᶠ j in u,height (x.rep j)≤(price M R+ε)*rate M j := by
  obtain ⟨b,⟨_,x,g,k⟩,a⟩ := exists_lt_of_csInf_lt h
    (show price M R< price M R+ε from lt_add_of_pos_right _ e)
  exact ⟨x,g,k.mono fun j v => v.trans (mul_le_mul_of_nonneg_right a.le
    (Real.log_natCast_nonneg _))⟩

#print axioms available
#print axioms price
#print axioms nonneg
#print axioms minimum
#print axioms choose_low
end
end SigmaParcel
