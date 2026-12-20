import SigmaSpinClosed
import OAI.NumberTheory.Vojta.Geometry.Ultrafield.Basic

/-! The complex ultrapower accommodates specializations by algebraic closedness. -/

namespace SigmaSpin
noncomputable section
open SigmaContact Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open scoped Classical
variable {u : Ultrafilter ℕ} {s : ℚ} {L : ℕ}

abbrev World (u : Ultrafilter ℕ) := Ultrafield u (fun _ => ℂ)
open Polynomial

theorem closed (u : Ultrafilter ℕ) : IsAlgClosed (World u) := by
  apply IsAlgClosed.of_exists_root
  intro p m h
  have t : 0< p.natDegree := by
    by_contra! bad
    have z := Nat.eq_zero_of_le_zero bad
    have i := eq_C_of_natDegree_eq_zero z
    have g : p.coeff 0=1 := by rw [←z,coeff_natDegree,m.leadingCoeff]
    rw [g,map_one] at i
    exact h.not_isUnit (i ▸ isUnit_one)
  have c : p.coeff p.natDegree≠0 := by rw [coeff_natDegree,m.leadingCoeff];exact one_ne_zero
  let f : (ℕ → ℂ) →+* World u := Ultrafield.mk
  obtain ⟨q,rfl⟩ := Polynomial.map_surjective f mk_surjective p
  rw [coeff_map] at c
  let ev := Pi.evalRingHom (fun _ : ℕ => ℂ)
  have l : ∀ᶠ i in u, ∃ z : ℂ,(q.map (ev i)).IsRoot z := by
    filter_upwards [mk_ne_zero.mp c] with i a
    apply IsAlgClosed.exists_root
    apply ne_of_gt
    apply natDegree_pos_iff_degree_pos.mp
    apply t.trans_le
    apply le_natDegree_of_ne_zero
    rw [coeff_map]
    exact a
  let z : ℕ → ℂ := fun i => if b : ∃ x, (q.map (ev i)).IsRoot x then b.choose else 0
  refine ⟨f z,?_⟩
  rw [eval_map_apply]
  apply mk_eq_zero.mpr
  filter_upwards [l] with i hi
  have a : (q.map (ev i)).IsRoot (ev i z) := by
    change (q.map (ev i)).IsRoot (z i)
    rw [show z i=hi.choose by simp only [z,dite_eq_left hi]]
    exact hi.choose_spec
  rw [IsRoot.def,eval_map_apply] at a
  exact a

#print axioms closed
end
end SigmaSpin
