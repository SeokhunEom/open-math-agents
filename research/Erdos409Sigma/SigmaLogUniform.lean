import SigmaTwoPartialsAll

/-! A sublogarithmic envelope for every sequence gives a fixed positive fraction of the logarithm uniformly at all large levels. -/

namespace SigmaLogUniform
noncomputable section
open Filter Finset SigmaEnvelope
open Real (log)
open scoped Classical

lemma log_est (n : ℕ) (p : 0<n) : (Nat.log 2 n:ℝ)*log 2 ≤ log n := by
  have h := Nat.pow_log_le_self 2 p.ne'
  have t : (2:ℝ)^Nat.log 2 n ≤ n := by exact_mod_cast h
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) t

theorem uniform {P : ℕ → ℕ → Prop}
    (h : ∀ B, Slow B → ∃ M, ∀ m ≥ M, P m (B m)) :
    ∃ D M : ℕ, 0 < D ∧ ∀ m ≥ M, ∀ c : ℕ, 0 < c → D*c ≤ Nat.log 2 m → P m c := by
  by_contra! no
  have bad (k : ℕ) : ∃ m c : ℕ, k < m ∧ 0 < c ∧ (k+1)*c ≤ Nat.log 2 m ∧ ¬ P m c := by
    obtain ⟨m,e,c,f,p,v⟩ := no (k+1) (k+1) (by omega)
    exact ⟨m,c,e,f,p,v⟩
  choose n a hn ha bound fail using bad
  let t (m : ℕ) := ∃ k, n k=m
  let B (m : ℕ) := if s : t m then a (Classical.choose s) else 1
  have pos (m : ℕ) : 0<B m := by
    unfold B
    split
    · exact ha _
    · exact Nat.one_pos
  have thin : Slow B := by
    refine ⟨pos,?_⟩
    intro k
    have lp : 0<log 2 := Real.log_pos (by norm_num)
    obtain ⟨K,l⟩ := exists_nat_gt (k/log 2)
    have high : k < K*log 2 := (div_lt_iff₀ lp).mp l
    filter_upwards [eventually_gt_atTop (∑ j∈range K,n j),
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop k)]
      with m g w
    unfold B
    split
    · rename_i s
      let j := Classical.choose s
      have e : n j=m := Classical.choose_spec s
      have big : K≤j := by
        by_contra! z
        have v := single_le_sum (f:=n) (fun i _ => Nat.zero_le (n i)) (mem_range.mpr z)
        exact g.not_ge (e ▸ v)
      have b : (K:ℝ)*(a j:ℝ) ≤ Nat.log 2 m := by
        exact_mod_cast ((Nat.mul_le_mul_right (a j) (by omega : K≤j+1)).trans
          (by rw [←e]; exact bound j))
      have y := mul_lt_mul_of_pos_right high (show (0:ℝ)<a j by exact_mod_cast ha j)
      rw [mul_right_comm] at y
      exact y.trans_le ((mul_le_mul_of_nonneg_right b lp.le).trans (log_est m (by omega)))
    simpa using (show k < log m from w)
  obtain ⟨M,g⟩ := h B thin
  have e : t (n M) := ⟨M,rfl⟩
  have p := g (n M) (hn M).le
  dsimp only [B] at p
  rw [dite_eq_left e] at p
  have l : n (Classical.choose e) = n M := Classical.choose_spec e
  exact fail (Classical.choose e) (l.symm ▸ p)

lemma sq_le (n : ℕ) (p : 4≤n) : n^2 ≤ 2^n := by
  induction n,p using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ 2]; nlinarith

lemma sublinear (k : ℕ) : ∀ᶠ j : ℕ in atTop, k*Nat.log 2 j < j := by
  filter_upwards [eventually_ge_atTop (2^(k+4))] with j h
  have p := Nat.le_log_of_pow_le (by decide : 1<2) h
  have q := sq_le (Nat.log 2 j) (by omega)
  rw [sq] at q
  have g : j≠0 := (lt_of_lt_of_le (by positivity) h).ne'
  exact (Nat.mul_lt_mul_of_pos_right (by omega : k<Nat.log 2 j) (by omega : 0<Nat.log 2 j)).trans_le
    (q.trans (Nat.pow_log_le_self _ g))

lemma log_scale {m j : ℕ} (p : 2≤ m) (b : 0< j) (h : j ≤ m^2) :
    Nat.log 2 j ≤ 4*Nat.log 2 m := by
  have t := Nat.lt_pow_succ_log_self (by decide : 1<2) m
  have z := h.trans_lt (Nat.pow_lt_pow_left t (by decide : 2≠0))
  rw [←pow_mul] at z
  have g := Nat.log_lt_of_lt_pow b.ne' z
  have l := Nat.log_pos (by decide : 1<2) p
  omega

#print axioms log_est
#print axioms uniform
#print axioms sq_le
#print axioms sublinear
#print axioms log_scale
end
end SigmaLogUniform
