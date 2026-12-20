import SigmaRouteIsolation

/-! At each transition both reciprocals are controlled by the relative increase. -/

namespace SigmaRoute
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaTables (Broad plain)
open SigmaGaps (Population pos)
open SigmaQuint (Offset origin floor)
open SigmaHarvest (start stop code bill slot)
variable {u : Ultrafilter ℕ} {N M J p : ℕ → ℕ} {d k i j n B : ℕ}
variable {X A Q : ℕ → ℕ → ℕ} {a q : ℕ → ℕ}

abbrev value (a q : ℕ → ℕ) (j : ℕ) := a j * q j^2

lemma Chain.positive (h : Chain 0 B n a q) (e : i≤ n) : 0< value a q i := by
  obtain ⟨p,s,_⟩ := h.1 i e
  exact Nat.mul_pos p.pos (pow_pos s.pos _)

lemma Chain.advance (h : Chain 0 B n a q) (e : i< n) :
    value a q i < value a q (i+1) ∧
    value a q i ≤ a i*(value a q (i+1)-value a q i) ∧
    value a q i ≤ q i*(value a q (i+1)-value a q i) := by
  have t : value a q (i+1)=value a q i+(q i^2+a i*q i+(a i+q i)) := by
    apply Nat.add_right_cancel (m:=1)
    rw [show value a q (i+1)+1=_ from h.2 i e]
    unfold value
    ring
  obtain ⟨p,s,_⟩ := h.1 i e.le
  rw [t,Nat.add_sub_cancel_left]
  refine ⟨Nat.lt_add_of_pos_right (by have := p.pos;omega),
    Nat.mul_le_mul_left _ (by omega),?_⟩
  rw [show value a q i=q i*(a i*q i) by unfold value;ring]
  exact Nat.mul_le_mul_left _ (by omega)

lemma Chain.mono (h : Chain 0 B n a q) (e : i≤ j) (r : j≤ n) :
    value a q i ≤ value a q j := by
  induction j,e using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (Nat.le_of_succ_le r)).trans (h.advance r).1.le

lemma Chain.strict (h : Chain 0 B n a q) (e : i< j) (r : j≤ n) :
    value a q i < value a q j := (h.advance (e.trans_le r)).1.trans_le (h.mono e r)

lemma Chain.avoid (h : Chain 0 B n a q) (e : i≤ j) (r : j< k) (t : k≤ n)
    (w : d * (value a q k - value a q i) < value a q i) : d< a j ∧ d< q j := by
  obtain ⟨_,v,b⟩ := h.advance (r.trans_le t)
  have l : d * (value a q (j+1) - value a q j) < value a q j :=
    (Nat.mul_le_mul_left d (tsub_le_tsub (h.mono r t)
      (h.mono e (r.le.trans t)))).trans_lt (w.trans_le (h.mono e (r.le.trans t)))
  exact ⟨lt_of_not_ge fun z => l.not_ge (v.trans (Nat.mul_le_mul_right _ z)),
    lt_of_not_ge fun z => l.not_ge (b.trans (Nat.mul_le_mul_right _ z))⟩

#print axioms Chain.advance
#print axioms Chain.strict
#print axioms Chain.avoid
end
end SigmaRoute
