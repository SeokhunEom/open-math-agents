import SigmaJetsInverse

/-! The first index attaining a finite Gauss norm. -/

namespace SigmaPeak
noncomputable section
open Filter Finset SigmaProbes
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}

structure First (p n : ℕ) (x : ℕ → ℚ) (j : ℕ) : Prop where
  le : j≤n
  bound : ∀ i≤n,padicNorm p (x i) ≤ padicNorm p (x j)
  strict : ∀ i< j,padicNorm p (x i) < padicNorm p (x j)

omit [Fact p.Prime] in
lemma first (p n : ℕ) (x : ℕ → ℚ) : ∃ j,First p n x j := by
  obtain ⟨k,u,v⟩ := exists_max_image (range (n+1)) (fun i => padicNorm p (x i))
    ⟨0,mem_range.mpr (Nat.succ_pos n)⟩
  have g : ∃ j, j≤n ∧ padicNorm p (x j)=padicNorm p (x k) :=
    ⟨k,Nat.le_of_lt_succ (mem_range.mp u),rfl⟩
  obtain ⟨a,b⟩ := Nat.find_spec g
  refine ⟨Nat.find g,a,?_,?_⟩
  · intro i hi
    rw [b]
    exact v i (mem_range.mpr (Nat.lt_succ_of_le hi))
  · intro i hi
    rw [b]
    have q := hi.le.trans a
    exact lt_of_le_of_ne (v i (mem_range.mpr (Nat.lt_succ_of_le q))) fun e =>
      hi.not_ge (Nat.find_min' g ⟨q,e⟩)

lemma peak {A : Type} {s : Finset A} {i : A} {f : A → ℚ} (u : i∈s)
    (pos : 0<padicNorm p (f i))
    (h : ∀ j∈s,j≠i → padicNorm p (f j) < padicNorm p (f i)) :
    padicNorm p (∑ j∈s,f j)=padicNorm p (f i) := by
  have e : padicNorm p (∑ j∈s.erase i,f j) < padicNorm p (f i) :=
    padicNorm.sum_lt' (fun j hj => h j (mem_of_mem_erase hj) (mem_erase.mp hj).1) pos
  rw [←add_sum_erase _ _ u,padicNorm.add_eq_max_of_ne e.ne',max_eq_left e.le]

#print axioms first
#print axioms peak
end
end SigmaPeak
