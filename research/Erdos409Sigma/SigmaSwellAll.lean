import SigmaSurfAll

/-! Average the simultaneous local scores over consecutive integer
multipliers. At a finite place, all but one of these multipliers lose
at most the order of a fixed factorial. -/

namespace SigmaSwell
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog SigmaSum
open ArithmeticJacobian hiding income
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaSound (score rows successors score_nn step_bound)
open SigmaStrand (PaysMany)
open Real (log)
variable {n m a k : ℕ} {B : ℝ} {y : ℕ → ℚ}

/-- Any two distinct members differ by a nonzero divisor of n!. -/
lemma compare (v : FinPlace ℚ) (m n : ℕ) (i j : Fin (n+1)) (g : i< j) :
    min (ord v ((m+i.val:ℕ):ℤ)) (ord v ((m+j.val:ℕ):ℤ))≤ord v (n.factorial:ℤ) := by
  have t : i.val< j.val := g
  have e : j.val-i.val ∣ n.factorial := Nat.dvd_factorial (by omega) (by omega)
  obtain ⟨d,h⟩ := e
  apply ord.linear v (-(d:ℤ)) d (by exact_mod_cast (Nat.factorial_pos n).ne')
  rw [h,Nat.cast_mul,Nat.cast_sub t.le]
  push_cast
  ring

lemma exception (v : FinPlace ℚ) (m n : ℕ) :
    ∃ e : Fin (n+1),∀ j : Fin (n+1),j≠e →
      ord v ((m+j.val:ℕ):ℤ)≤ord v (n.factorial:ℤ) := by
  obtain ⟨e,_,f⟩ := exists_max_image univ (fun i : Fin (n+1) => ord v ((m+i.val:ℕ):ℤ))
    (univ_nonempty)
  refine ⟨e,fun j h => ?_⟩
  have d : ord v ((m+j.val:ℕ):ℤ)≤ord v ((m+e.val:ℕ):ℤ) := f j (mem_univ j)
  rcases lt_or_gt_of_ne h with t|t
  · simpa only [min_eq_left d] using compare v m n j e t
  simpa only [min_eq_right d] using compare v m n e j t

lemma average_le (w : 0<n) {A : ℝ} (f : Fin (n+1) → ℝ) (p : ∀ j,0≤ f j)
    (e : Fin (n+1)) (g : ∀ j,j≠e → A≤f j) : A≤ (n:ℝ)⁻¹*∑ j,f j := by
  have m : (univ.erase e).card=n := by simp
  have h := sum_le_sum (s:=univ.erase e) (fun j t => g j (mem_erase.mp t).1)
  rw [sum_const,m,nsmul_eq_mul] at h
  exact (le_inv_mul_iff₀ (by positivity : (0:ℝ)<n)).mpr
    (h.trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun i _ _ => p i)))

def charge (n : ℕ) (v : Place ℚ) :=
  arch v (log (n.factorial:ℝ))-log (v.abv (n.factorial:ℚ))

lemma charge_fin (n : ℕ) (v : FinPlace ℚ) : charge n v.place=ord v (n.factorial:ℤ) := by
  rw [charge,show v.place=Place.fin v from rfl,
    arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h;cases h)),
    zero_sub,Place.abv_fin,ord,Int.cast_natCast]

lemma charge_inf (n : ℕ) (v : NumberField.InfinitePlace ℚ) :
    charge n (.inf v)=0 := by
  rw [charge,arch_eq (by exact (show (Place.inf v).IsInf from rfl)),real_log,
    Rat.cast_natCast,sub_self]

lemma charge_nn (n : ℕ) (v : Place ℚ) : 0≤ charge n v := by
  cases v with
  | fin v => exact (charge_fin n v).symm ▸ ord.nonneg _ _
  | inf v => exact (charge_inf n v).ge

lemma charge_mean (n : ℕ) : HasMean (charge n) (log (n.factorial:ℝ)) := by
  have h := (hasMean_arch (P:=Place ℚ) (log (n.factorial:ℝ))).sub (hasMean_log (n.factorial:ℚ))
  rw [sub_zero] at h
  exact h

def pool (k m n : ℕ) (y : ℕ → ℚ) (v : Place ℚ) :=
  (n:ℝ)⁻¹*(∑ j : Fin (n+1),score k (m+j.val) y v)+charge n v

lemma pool_nn (k m n : ℕ) (y : ℕ → ℚ) (v : Place ℚ) : 0≤pool k m n y v :=
  add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ => score_nn ..)) (charge_nn ..)

lemma pool_mean (k m n : ℕ) (y : ℕ → ℚ) :
    HasMean (pool k m n y) ((n:ℝ)⁻¹*(∑ j : Fin (n+1),mean (score k (m+j.val) y))+
      log (n.factorial:ℝ)) := by
  have h := hasMean_sum (s:=univ) (fun j : Fin (n+1) => fun _ =>
    SigmaSound.average (rows k y) (successors k (m+j.val) y))
  exact (h.const_mul ((n:ℝ)⁻¹)).add (charge_mean n)

lemma finite_step (h : ∀ j≤ k,y j≠0) (p : 0< m) (w : 0< n)
    (v : FinPlace ℚ) (j : ℕ) (g : j< k) :
    log (v.abv (y (j+1))) - log (v.abv (y j)) - fee (y j) v.place ≤ pool k m n y v.place := by
  obtain ⟨e,t⟩ := exception v m n
  rw [pool,←sub_le_iff_le_add,charge_fin]
  apply average_le w (fun b : Fin (n+1) => score k (m+b.val) y v.place) (fun _ => score_nn ..) e
  intro b f
  have z := SigmaSound.cost h (by omega : 0< m+b.val) v.place j g
  have d := t b f
  rw [ord,Int.cast_natCast] at d
  simp only [show v.place=Place.fin v from rfl,Place.abv_fin] at z ⊢
  linarith only [d,z]

/-- When the first positive logarithm occurs, its size is bounded by
the common local score. From then on the score covers every local fee. -/
lemma finite_chain (i : y 0=(a:ℚ)) (h : ∀ j≤ k,y j≠0) (p : 0< m) (w : 0< n)
    (v : FinPlace ℚ) (j : ℕ) (g : j≤ k) :
    log (v.abv (y j))≤2*(j:ℝ)*pool k m n y v.place ∧
      (0< log (v.abv (y j)) → step v.place≤ pool k m n y v.place) := by
  have nn := pool_nn k m n y v.place
  induction j with
  | zero =>
    have t := ord.unit_bound v a
    rw [Int.cast_natCast] at t
    have e := Real.log_nonpos (v.abv.nonneg _) t
    rw [i,Nat.cast_zero,mul_zero,zero_mul]
    exact ⟨e,fun z => (e.not_gt z).elim⟩
  | succ j ih =>
    obtain ⟨a₀,b⟩ := ih (by omega)
    have r := finite_step h p w v j g
    rw [Nat.cast_succ]
    rcases lt_or_ge 0 (log (v.abv (y j))) with f|f
    · have t := b f
      have w := (SigmaRank.fee_bound (y j) v.place).trans t
      exact ⟨by linarith only [a₀,r,w],fun _ => t⟩
    have d := SigmaSum.uncharge v (h j (by omega))
    change _≤2*max 0 (log (v.abv (y j))) at d
    rw [max_eq_left f,mul_zero] at d
    have e : log (v.abv (y (j+1)))≤pool k m n y v.place := by linarith only [r,d]
    refine ⟨?_,fun x => (step_bound v.place (h (j+1) g) x).trans e⟩
    exact e.trans (le_mul_of_one_le_left nn (by linarith only [Nat.cast_nonneg (α:=ℝ) j]))

lemma infinite_chain (h : ∀ j≤ k,y j≠0) (p : 0< m) (w : 0< n)
    (v : NumberField.InfinitePlace ℚ) :
    (k:ℝ)*log m-log (y 0:ℝ)+log (y k:ℝ) ≤ (k:ℝ)*pool k m n y (.inf v) := by
  rw [pool,charge_inf,add_zero,mul_left_comm,Finset.mul_sum]
  apply average_le w (fun j : Fin (n+1) => (k:ℝ)*score k (m+j.val) y (.inf v))
    (fun _ => mul_nonneg (Nat.cast_nonneg _) (score_nn ..)) 0
  intro j _
  have f := SigmaSound.infinite_chain h (by omega : 0< m+j.val) v k le_rfl
  have b := mul_le_mul_of_nonneg_left (log_le_nat p (Nat.le_add_right m j.val))
    (Nat.cast_nonneg (α:=ℝ) k)
  linarith only [f,b]

lemma pointwise (i : y 0=(a:ℚ)) (h : ∀ j≤ k,y j≠0) (p : 0< m) (w : 0< n)
    (v : Place ℚ) :
    arch v ((k:ℝ)*log m-log (y 0:ℝ))+log (v.abv (y k))≤2*(k:ℝ)*pool k m n y v := by
  cases v with
  | fin v =>
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h;cases h)),zero_add]
    exact (finite_chain i h p w v k le_rfl).1
  | inf v =>
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),real_log,mul_assoc]
    exact (infinite_chain h p w v).trans
      (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (pool_nn ..)) (by norm_num))

lemma bound (i : y 0=(a:ℚ)) (h : ∀ j≤ k,y j≠0) (p : 0< m) (w : 0< n) :
    (k:ℝ)*log m-log (y 0:ℝ)≤2*(k:ℝ)*
      ((n:ℝ)⁻¹*(∑ j : Fin (n+1),mean (score k (m+j.val) y))+log (n.factorial:ℝ)) := by
  have a₀ := (hasMean_arch (P:=Place ℚ) ((k:ℝ)*log m-log (y 0:ℝ))).add (hasMean_log (y k))
  have b₀ := (pool_mean k m n y).const_mul (2*(k:ℝ))
  simpa only [add_zero] using a₀.le b₀ (pointwise i h p w)

theorem many (i : y 0=(a:ℚ)) (h : ∀ j≤ k,y j≠0) (p : 0< m) (w : 0< n)
    (g : log (y 0:ℝ)+2*(k:ℝ)*((((n:ℝ)+1)/n)*B+log (n.factorial:ℝ)) < (k:ℝ)*log m) :
    ∃ b≤ n,PaysMany (fun j : Fin k => y j.val) (fun j => ((m+b:ℕ):ℚ)*y (j.val+1)) B := by
  by_contra! z
  have d (j : Fin (n+1)) : mean (score k (m+j.val) y)≤ B := le_of_not_ge
    (fun t => z j.val (by omega) (SigmaSound.pays t))
  have q := sum_le_sum (s:=univ) (fun j _ => d j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at q
  have b := mul_le_mul_of_nonneg_left q (show 0≤(n:ℝ)⁻¹ by positivity)
  rw [←mul_assoc,←div_eq_inv_mul ((n:ℝ)+1)] at b
  have u := mul_le_mul_of_nonneg_left (add_le_add b (le_refl (log (n.factorial:ℝ))))
    (show 0≤ 2*(k:ℝ) by positivity)
  linarith only [g,(bound i h p w).trans u]


theorem many_mul (i : y 0=(a:ℚ)) (h : ∀ j≤ k,y j≠0) (p : 0< m) (w : 0< n)
    (g : (n:ℝ)*log (y 0:ℝ)+2*(k:ℝ)*(((n:ℝ)+1)*B+n*log (n.factorial:ℝ)) <
      (n:ℝ)*k*log m) :
    ∃ b≤ n,PaysMany (fun j : Fin k => y j.val) (fun j => ((m+b:ℕ):ℚ)*y (j.val+1)) B := by
  refine many i h p w ?_
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) n)
  have t : (n:ℝ)*(((n:ℝ)+1)/n)=(n:ℝ)+1 := mul_div_cancel₀ _ (by positivity)
  rw [mul_add, mul_left_comm (n:ℝ) (2*k:ℝ), mul_add, ←mul_assoc (n:ℝ) (_/_), t,
    ←mul_assoc (n:ℝ) (k:ℝ)]
  exact g

#print axioms compare
#print axioms exception
#print axioms average_le
#print axioms charge_fin
#print axioms charge_inf
#print axioms charge_nn
#print axioms charge_mean
#print axioms pool_nn
#print axioms pool_mean
#print axioms finite_step
#print axioms finite_chain
#print axioms infinite_chain
#print axioms pointwise
#print axioms bound
#print axioms many
#print axioms many_mul

end
end SigmaSwell
