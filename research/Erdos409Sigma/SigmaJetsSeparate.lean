import SigmaJetsDetect

/-! A nonzero shortest dependence would be defined over the constants. -/

namespace SigmaJets
noncomputable section
open Filter Finset Module OAI.NumberTheory.Transcendence.Fields
open scoped Classical
variable {L : Type} [Field L] [CharZero L] {K : Subfield L} {I : Type} [Fintype I]
variable {z : I → L} {x y : L} {n m : ℕ}

def support (a : I → L) := univ.filter fun i => a i≠0

theorem separate (h : Closed K) (r : LinearIndependent K z)
    (V : (I → L) → Prop) (u : V z)
    (v : ∀ D : Derivation K L L,∀ y,V y → V (fun i => D (y i)))
    (e : I → L) (p : Vanish V e) : e=0 := by
  by_contra bad
  have a : ∃ n : ℕ,∃ c : I → L,Vanish V c ∧ c≠0 ∧ (support c).card=n :=
    ⟨_,_,p,bad,rfl⟩
  obtain ⟨c,m,k,b⟩ := Nat.find_spec a
  obtain ⟨j,w⟩ : ∃ j,c j≠0 := Function.ne_iff.mp k
  let f i := (c j)⁻¹*c i
  have o : f j=1 := inv_mul_cancel₀ w
  have g : Vanish V f := normalized m j
  have l (i) : f i∈K := by
    apply fixed h
    intro D
    by_contra no
    let t (k : I) := D (f k)
    have nz : t≠0 := fun H => no (congrFun H i)
    have q := Nat.find_min' a ⟨t,differentiate g D (v D),nz,rfl⟩
    apply (b.trans_le q).not_gt
    apply card_lt_card
    refine ⟨?_,?_⟩
    · simp only [support,subset_iff,mem_filter,mem_univ,true_and]
      intro i hi eq
      exact hi (by simp [t,f,eq])
    · intro sub
      have hj := sub (show j∈support c from mem_filter.mpr ⟨mem_univ _,w⟩)
      exact (mem_filter.mp hj).2 (by simp [t,o])
  let d (i : I) : K := ⟨f i,l i⟩
  have eq : ∑ i,d i • z i=0 := g z u
  have q := Fintype.linearIndependent_iff.mp r d eq j
  exact one_ne_zero (o.symm.trans (congrArg (fun x : K => (x:L)) q))

#print axioms separate
end
end SigmaJets
