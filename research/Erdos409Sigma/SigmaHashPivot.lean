import SigmaHashAffine

/-! If two distinct cells meet the same affine equation, one slope coordinate is determined by all the others. -/

namespace SigmaHash
noncomputable section
open Finset
open scoped Classical
variable {H I : Type} [Fintype H] {p : ℕ}

lemma shift (h j : H) (x : H → ZMod p) (f g : H → ZMod p)
    (a : ∀ k, k ≠ j → f k = g k) :
    affine h x f - affine h x g = (f j - g j) * mask h x j := by
  rw [affine,affine,add_sub_add_left_eq_sub,←sum_sub_distrib]
  rw [sum_eq_single j,sub_mul]
  · intro k _ u
    rw [a k u,sub_self]
  simp

lemma determined [Fact p.Prime] (h j : H) (x y : H → ZMod p)
    (v : mask h x j ≠ mask h y j) (f g : H → ZMod p)
    (u : affine h x f = affine h y f) (t : affine h x g = affine h y g)
    (a : ∀ k, k ≠ j → f k = g k) : f = g := by
  have z := shift h j x f g a
  rw [u,t,shift h j y f g a] at z
  have m := sub_eq_zero.mpr z
  rw [←mul_sub] at m
  have r : f j = g j := sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_right (sub_ne_zero.mpr v.symm))
  funext k
  by_cases e : k = j
  · exact e.symm ▸ r
  exact a k e

lemma second [Fact p.Prime] (h : H) (x : I → H → ZMod p)
    (i j : I) (n : x i ≠ x j) :
    p^2*(univ.filter fun w => passes h x w i ∧ passes h x w j).card ≤
      Fintype.card (Coeff H p) := by
  let A := {w : Coeff H p // passes h x w i ∧ passes h x w j}
  have t (w : A) : affine h (x i) w.val.1 = affine h (x j) w.val.1 :=
    w.property.1.symm.trans w.property.2
  by_cases z : Nonempty A
  · obtain ⟨k,v⟩ := pivot h _ _ n _ (t z.some)
    let f : (ZMod p × ZMod p) × A → Coeff H p :=
      fun s => (Function.update s.2.val.1 k s.1.1,s.1.2)
    have a : Function.Injective f := by
      rintro ⟨⟨b,c⟩,w⟩ ⟨⟨d,e⟩,r⟩ l
      have q : Function.update w.val.1 k b = Function.update r.val.1 k d := congrArg Prod.fst l
      have y : b = d := by simpa only [Function.update_self] using congrFun q k
      have m : w.val.1 = r.val.1 := by
        refine determined h k _ _ v _ _ (t w) (t r) (fun u hu => ?_)
        simpa only [Function.update_of_ne hu] using congrFun q u
      have o : w.val.2 = r.val.2 := w.property.1.trans
        ((congrArg (affine h (x i)) m).trans r.property.1.symm)
      have ce : c = e := congrArg Prod.snd l
      exact Prod.ext (Prod.ext y ce) (Subtype.ext (Prod.ext m o))
    have b := Fintype.card_le_of_injective f a
    rw [Fintype.card_prod,Fintype.card_prod,ZMod.card] at b
    rw [sq,←Fintype.card_subtype]
    exact b
  have r : Fintype.card A = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp z)
  rw [←Fintype.card_subtype,r,mul_zero]
  exact Nat.zero_le _

theorem experiment [Fact p.Prime] (h : H) (x : I → H → ZMod p) :
    Trial p (passes h x) x := ⟨first h x,second h x⟩

#print axioms shift
#print axioms determined
#print axioms second
#print axioms experiment
end
end SigmaHash
