import SigmaStrandAll

/-! For a chain of nonzero rational numbers starting at an integer,
one of two coprime scalings yields a large simultaneous local income.
The estimate is uniform in the length of the chain. -/

namespace SigmaSound
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog SigmaSum
open ArithmeticJacobian hiding income
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaExcess (income)
open Real (log)

variable {I : Type} {k M L a : ℕ} {B : ℝ} {y : ℕ → ℚ}

open SigmaStrand (PaysMany)

section

variable [Fintype I] {x z : I → ℚ}

def choices (x z : I → ℚ) (v : Place ℚ) :=
  insert (0:ℝ) (univ.image fun i => SigmaExcess.income (x i) (z i/x i) v)

def best (x z : I → ℚ) (v : Place ℚ) :=
  (choices x z v).max' ⟨0,mem_insert_self ..⟩

lemma nonnegative (x z : I → ℚ) (v : Place ℚ) : 0≤ best x z v :=
  le_max' _ _ (mem_insert_self ..)

lemma dominates (x z : I → ℚ) (v : Place ℚ) (i : I) :
    income (x i) (z i/x i) v≤ best x z v :=
  le_max' (choices x z v) _ (mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ i,rfl⟩))

lemma attain (x z : I → ℚ) (v : Place ℚ) (p : 0< best x z v) :
    ∃ i,best x z v≤ income (x i) (z i/x i) v := by
  have h : best x z v∈choices x z v := max'_mem _ _
  obtain ⟨i,_,e⟩ := mem_image.mp ((mem_insert.mp h).resolve_left p.ne')
  exact ⟨i,e.ge⟩

lemma average (x z : I → ℚ) : HasMean (best x z) (mean (best x z)) := by
  refine ⟨?_,rfl⟩
  apply (Set.finite_iUnion (fun i : I => Place.hasFiniteSupport_log (z i/x i))).subset
  intro v e
  obtain ⟨i,h⟩ := attain x z v ((nonnegative x z v).lt_of_ne (Ne.symm e))
  refine Set.mem_iUnion.mpr ⟨i,?_⟩
  change log (v.abv (z i/x i))≠0
  have a := (nonnegative x z v).lt_of_ne (Ne.symm e)
  rw [income] at h
  linarith only [a,h,fee_nn (x i) v]

lemma pays (h : B≤ mean (best x z)) : PaysMany x z B :=
  ⟨_,_,h,average x z,attain x z⟩

end

abbrev rows (k : ℕ) (y : ℕ → ℚ) := fun j : Fin k => y j.val
abbrev successors (k M : ℕ) (y : ℕ → ℚ) := fun j : Fin k => (M:ℚ)*y (j.val+1)
abbrev score (k M : ℕ) (y : ℕ → ℚ) := best (rows k y) (successors k M y)
abbrev total (k M L : ℕ) (y : ℕ → ℚ) := fun v => score k M y v+score k L y v

lemma score_nn (k M : ℕ) (y : ℕ → ℚ) (v : Place ℚ) : 0≤ score k M y v :=
  nonnegative _ _ v

lemma total_nn (k M L : ℕ) (y : ℕ → ℚ) (v : Place ℚ) : 0≤ total k M L y v :=
  add_nonneg (score_nn ..) (score_nn ..)

lemma cost (n : ∀ j≤ k,y j≠0) (p : 0< M) (v : Place ℚ) (j : ℕ) (g : j< k) :
    log (v.abv (M:ℚ))+log (v.abv (y (j+1)))-log (v.abv (y j))-fee (y j) v≤ score k M y v := by
  have w := dominates (rows k y) (successors k M y) v ⟨j,g⟩
  change log (v.abv ((M:ℚ)*y (j+1)/y j))-fee (y j) v≤ score k M y v at w
  have a := v.abv.pos (show (M:ℚ)≠0 by positivity)
  have b := v.abv.pos (n (j+1) g)
  rwa [map_div₀,map_mul,Real.log_div (by positivity) (v.abv.pos (n j g.le)).ne',
    Real.log_mul a.ne' b.ne'] at w

lemma step_bound (v : Place ℚ) {x : ℚ} (n : x≠0) (p : 0< log (v.abv x)) :
    step v≤ log (v.abv x) := by
  have z : v.abv x≠1 := by
    intro e
    rw [e,Real.log_one] at p
    exact lt_irrefl _ p
  have w := (Transfer.step_ticks v x).le_abs_log (v.abv.pos n) z
  rwa [abs_of_pos p] at w

lemma finite_step (n : ∀ j≤ k,y j≠0) (p : 0< M) (q : 0< L) (c : M.Coprime L)
    (v : FinPlace ℚ) (j : ℕ) (g : j< k) :
    log (v.abv (y (j+1))) - log (v.abv (y j)) - fee (y j) v.place ≤ total k M L y v.place := by
  by_cases e : v.abv (M:ℚ)=1
  · have h := cost n p v.place j g
    rw [show v.place=Place.fin v from rfl,Place.abv_fin,e,Real.log_one,zero_add] at h
    exact h.trans (le_add_of_nonneg_right (score_nn ..))
  have d := SigmaRank.ord_strict (P:=v) (z:=(M:ℤ)) (by omega)
    (by simpa only [Int.cast_natCast] using e)
  have f := SigmaRank.unit_nat d q c
  have h := cost n q v.place j g
  rw [show v.place=Place.fin v from rfl,Place.abv_fin,f,Real.log_one,zero_add] at h
  exact h.trans (le_add_of_nonneg_left (score_nn ..))

/-- When the first positive logarithm occurs, its size is bounded by
the common local score. From then on the score covers every local fee. -/
lemma finite_chain (i : y 0=(a:ℚ)) (n : ∀ j≤ k,y j≠0) (p : 0< M) (q : 0< L)
    (c : M.Coprime L) (v : FinPlace ℚ) (j : ℕ) (g : j≤ k) :
    log (v.abv (y j))≤2*(j:ℝ)*total k M L y v.place ∧
      (0< log (v.abv (y j)) → step v.place≤ total k M L y v.place) := by
  have nn := total_nn k M L y v.place
  induction j with
  | zero =>
    have t := ord.unit_bound v a
    rw [Int.cast_natCast] at t
    have e := Real.log_nonpos (v.abv.nonneg _) t
    rw [i,Nat.cast_zero,mul_zero,zero_mul]
    exact ⟨e,fun z => (e.not_gt z).elim⟩
  | succ j ih =>
    obtain ⟨a₀,b⟩ := ih (by omega)
    have r := finite_step n p q c v j g
    rw [Nat.cast_succ]
    rcases lt_or_ge 0 (log (v.abv (y j))) with f|f
    · have t := b f
      have w := (SigmaRank.fee_bound (y j) v.place).trans t
      exact ⟨by linarith only [a₀,r,w],fun _ => t⟩
    have d := SigmaSum.uncharge v (n j (by omega))
    change _≤2*max 0 (log (v.abv (y j))) at d
    rw [max_eq_left f,mul_zero] at d
    have e : log (v.abv (y (j+1)))≤total k M L y v.place := by linarith only [r,d]
    refine ⟨?_,fun x => (step_bound v.place (n (j+1) g) x).trans e⟩
    exact e.trans (le_mul_of_one_le_left nn (by linarith only [Nat.cast_nonneg (α:=ℝ) j]))

lemma infinite_chain (n : ∀ j≤ k,y j≠0) (p : 0< M)
    (v : NumberField.InfinitePlace ℚ) (j : ℕ) (g : j≤ k) :
    (j:ℝ)*log M-log (y 0:ℝ)+log (y j:ℝ) ≤ (j:ℝ)*score k M y (.inf v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := cost n p (.inf v) j g
    have d : fee (y j) (.inf v)=0 := le_antisymm (penalty_le _ _) (fee_nn _ _)
    rw [real_log,real_log,real_log,Rat.cast_natCast,d] at h
    rw [Nat.cast_succ]
    linarith only [h,ih (by omega)]

lemma pointwise (i : y 0=(a:ℚ)) (n : ∀ j≤ k,y j≠0) (p : 0< M) (q : 0< L)
    (c : M.Coprime L) (v : Place ℚ) :
    arch v ((k:ℝ)*log M-log (y 0:ℝ))+log (v.abv (y k))≤2*(k:ℝ)*total k M L y v := by
  cases v with
  | fin v =>
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h;cases h)),zero_add]
    exact (finite_chain i n p q c v k le_rfl).1
  | inf v =>
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),real_log]
    refine (infinite_chain n p v k le_rfl).trans ?_
    rw [mul_comm 2 (k:ℝ),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (le_add_of_nonneg_right (score_nn k L y (.inf v))).trans
      (le_mul_of_one_le_left (total_nn ..) (by norm_num))

lemma bound (i : y 0=(a:ℚ)) (n : ∀ j≤ k,y j≠0) (p : 0< M) (q : 0< L)
    (c : M.Coprime L) :
    (k:ℝ)*log M-log (y 0:ℝ)≤2*(k:ℝ)*(mean (score k M y)+mean (score k L y)) := by
  have a₀ := (hasMean_arch (P:=Place ℚ) ((k:ℝ)*log M-log (y 0:ℝ))).add (hasMean_log (y k))
  have b₀ := ((average (rows k y) (successors k M y)).add
    (average (rows k y) (successors k L y))).const_mul (2*(k:ℝ))
  simpa only [add_zero] using a₀.le b₀ (pointwise i n p q c)

theorem either (i : y 0=(a:ℚ)) (n : ∀ j≤ k,y j≠0) (p : 0< M) (q : 0< L)
    (c : M.Coprime L) (g : log (y 0:ℝ)+4*(k:ℝ)*B < (k:ℝ)*log M) :
    PaysMany (fun j : Fin k => y j.val) (fun j => (M:ℚ)*y (j.val+1)) B ∨
    PaysMany (fun j : Fin k => y j.val) (fun j => (L:ℚ)*y (j.val+1)) B := by
  by_cases w : B≤ mean (score k M y)
  · exact .inl (pays w)
  right
  apply pays
  change B≤ mean (score k L y)
  by_contra! h
  have f := mul_le_mul_of_nonneg_left (add_le_add (not_le.mp w).le h.le)
    (show 0≤ 2*(k:ℝ) by positivity)
  linarith only [g,(bound i n p q c).trans f]

#print axioms nonnegative
#print axioms dominates
#print axioms attain
#print axioms average
#print axioms pays
#print axioms score_nn
#print axioms total_nn
#print axioms cost
#print axioms step_bound
#print axioms finite_step
#print axioms finite_chain
#print axioms infinite_chain
#print axioms pointwise
#print axioms bound
#print axioms either

end
end SigmaSound
