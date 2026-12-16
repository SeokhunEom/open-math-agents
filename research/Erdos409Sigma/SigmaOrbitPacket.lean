import SigmaOrbitSpace

/-! Finite spectral decompositions and the single weight forced by an inverse. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

lemma expansion (c : x ∈ pool D) : Nonempty (Packet D ⊤ x) := by
  obtain ⟨s,hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp c
  obtain ⟨f,hf⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
  let v (p : F) : K := (f p).val
  refine ⟨⟨s.filter (fun p => v p≠0),v,?_,fun p hp => (mem_filter.mp hp).2,
    fun p _ => Submodule.mem_top,fun p _ => (f p).property⟩⟩
  rw [sum_filter_of_ne (fun _ _ h => h)]
  exact hf

variable [CharZero F]

lemma ends (hx : x∈pool D) (hy : y∈pool D) (e : x*y=1) :
    ∃ p : F,x∈part D p ∧ y∈part D (-p) := by
  obtain ⟨u⟩ := expansion hx
  obtain ⟨v⟩ := expansion hy
  obtain ⟨o,l⟩ := grading (u.support ∪ v.support)
  have i : Set.InjOn o u.support := l.mono (fun _ h => mem_union_left _ h)
  have j : Set.InjOn o v.support := l.mono (fun _ h => mem_union_right _ h)
  obtain ⟨p,hp,a,b⟩ := u.big (left_ne_zero_of_mul_eq_one e) i
  obtain ⟨q,hq,c,d⟩ := v.big (right_ne_zero_of_mul_eq_one e) j
  obtain ⟨r,hr,f,g⟩ := u.small (left_ne_zero_of_mul_eq_one e) i
  obtain ⟨s,hs,h,k⟩ := v.small (right_ne_zero_of_mul_eq_one e) j
  have z := a.mul c
  have w := f.mul h
  rw [e] at z w
  have m := (z.same (constant o D.map_one_eq_zero one_ne_zero)).1
  have n := (w.same (constant (-o) D.map_one_eq_zero one_ne_zero)).1
  have o₁ := congrArg o m
  have o₂ := congrArg o n
  rw [map_add,map_zero] at o₁ o₂
  have u₁ : ∀ t∈u.support,t=p := fun t ht => i ht hp (by linarith [b t ht,g t ht,d s hs])
  have u₂ : ∀ t∈v.support,t=q := fun t ht => j ht hq (by linarith [d t ht,k t ht,b r hr])
  have qq : q = -p := eq_neg_of_add_eq_zero_right m
  exact ⟨p,by rw [u.only hp u₁]; exact a.member,
    by rw [←qq,v.only hq u₂]; exact c.member⟩

#print axioms expansion
#print axioms ends
end
end SigmaOrbit
