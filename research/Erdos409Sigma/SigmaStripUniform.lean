import SigmaStripAllChains

/-! A common exponent bounds both the local complexity and the size of the box multiplier. -/

namespace SigmaStripCover
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaStrip (Probe complexity Pass)
open SigmaStripSample (Spread)
open SigmaGenericPair (Diffuse)
open SigmaSieve (Chain)

variable {n m d b e k w : ℕ} {E F : Finset Pair} {V W : Set Pair}
variable {X Y : Set ℕ} {u : Ultrafilter ℕ} {N q a : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ}
variable {j : ℕ}

lemma interpolate {n a : ℕ → ℕ} (ha : ∀ j, 0<a j) (bound : ∀ j,a j^(j+1) ≤ n j) :
    SigmaEnvelope.Cap (fun m => if s : ∃ j,n j=m then a (Classical.choose s) else 1) := by
  refine ⟨fun m => ?_,?_⟩
  · split
    · exact ha _
    exact Nat.one_pos
  intro k _
  obtain ⟨K,l⟩ := exists_nat_gt k
  filter_upwards [eventually_gt_atTop (∑ j∈range K,n j),eventually_gt_atTop (1:ℕ)] with m g w
  have lp : 0 < log m := Real.log_pos (by exact_mod_cast w)
  split
  · rename_i s
    let j := Classical.choose s
    have e : n j=m := Classical.choose_spec s
    have big : K≤j := by
      by_contra! z
      have v := single_le_sum (f:=n) (fun i _ => Nat.zero_le (n i)) (mem_range.mpr z)
      exact g.not_ge (e ▸ v)
    by_cases u : a j=1
    · change k * log (a j) < log m
      simpa [u] using lp
    have y : 0 < log (a j) := Real.log_pos (by exact_mod_cast (show 1<a j by have := ha j; omega))
    have f : (a j:ℝ)^(j+1) ≤ m := by exact_mod_cast (e ▸ bound j : a j^(j+1) ≤ m)
    have x := Real.log_le_log (by have := ha j; positivity) f
    rw [Real.log_pow] at x
    exact (mul_lt_mul_of_pos_right (l.trans_le (by exact_mod_cast (show K≤j+1 by omega))) y).trans_le x
  simpa using lp

theorem diagonal {P : ℕ → ℕ → ℕ → Prop}
    (mono : ∀ d e n b : ℕ, 0<n → d≤e → P d n b → P e n b)
    (good : ∀ B, SigmaEnvelope.Cap B → ∃ d, ∀ᶠ n in atTop,P d n (B n)) :
    ∃ d T : ℕ, 0<d ∧ ∀ n ≥ T, ∀ b : ℕ, 0<b → b^d ≤ n → P d n b := by
  by_contra! no
  have bad (k : ℕ) : ∃ m c : ℕ, k < m ∧ 0 < c ∧ c^(k+1) ≤ m ∧ ¬ P (k+1) m c := by
    obtain ⟨m,e,c,f,p,v⟩ := no (k+1) (k+1) (by omega)
    exact ⟨m,c,e,f,p,v⟩
  choose n a hn ha bound fail using bad
  obtain ⟨d,z⟩ := good _ (interpolate ha bound)
  obtain ⟨M,g⟩ := eventually_atTop.1 z
  let r := M + ∑ j∈range d,n j
  have big : (∑ j∈range d,n j) < n r := lt_of_le_of_lt (Nat.le_add_left _ M) (hn r)
  have e : ∃ j,n j=n r := ⟨r,rfl⟩
  let j := Classical.choose e
  have l : n j=n r := Classical.choose_spec e
  have u : d≤j := by
    by_contra! b
    exact big.not_ge (l ▸ single_le_sum (f:=n) (fun i _ => Nat.zero_le (n i)) (mem_range.mpr b))
  have p := g (n r) (le_trans (Nat.le_add_right _ _) (hn r).le)
  rw [dite_eq_left e] at p
  exact fail j (mono d (j+1) (n j) _ (by have := hn j; omega) (by omega) (l.symm ▸ p))

theorem uniform : ∃ d T : ℕ, 0<d ∧ ∀ n ≥ T, ∀ b : ℕ, 0<b → b^d ≤ n → Bound d n b :=
  diagonal (fun _ _ _ _ p s h => h.increase p s) (fun _ => cover)

#print axioms interpolate
#print axioms diagonal
#print axioms uniform
end
end SigmaStripCover
