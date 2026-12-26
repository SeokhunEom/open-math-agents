import Mathlib

/-! Conditional reductions with the same statements on both supported Lean pins. -/
namespace SigmaObsidianPin

theorem chosen {P : Prop} {D : Decidable P} (h : P) {α : Sort*} {x y : α} :
    (if P then x else y)=x := by
  cases D with
  | isTrue _ => rfl
  | isFalse f => exact (f h).elim

theorem rejected {P : Prop} {D : Decidable P} (h : ¬ P) {α : Sort*} {x y : α} :
    (if P then x else y)=y := by
  cases D with
  | isFalse _ => rfl
  | isTrue p => exact (h p).elim

theorem certain {α : Sort*} {D : Decidable True} (x y : α) :
    (if True then x else y)=x := by
  cases D with
  | isTrue _ => rfl
  | isFalse f => exact (f trivial).elim

theorem dependent {P : Prop} {D : Decidable P} (h : P) {α : Sort*}
    {x : P → α} {y : ¬P → α} : dite P x y = x h := by
  cases D with
  | isTrue _ => rfl
  | isFalse f => exact (f h).elim

#print axioms chosen
#print axioms rejected
#print axioms certain
#print axioms dependent

end SigmaObsidianPin

/-!
A weighted form of Gallagher's larger sieve for a possibly
incomplete probability mass function.
-/

namespace SigmaObsidianSieve
noncomputable section
open Finset
open Real (log)

variable {I : Type} [Fintype I] {S : Finset ℕ} {H p : ℕ} {B : I → ℕ}
variable {m : I → ℝ} {δ η : ℝ}

/-- The logarithmic size of the moduli. -/
def theta (S : Finset ℕ) : ℝ := ∑ p∈S,log p

/-- The comparison mass for averaging over prime moduli. -/
def mass (S : Finset ℕ) : ℝ := ∑ p∈S,log p/p

/-- Probability of a collision among two independent draws. -/
def collision (m : I → ℝ) (B : I → ℕ) (p : ℕ) : ℝ :=
  ∑ i,∑ j,if B i % p=B j % p then m i*m j else 0

lemma divisors (f : ∀ p∈S,p.Prime) (h : 0<H) :
    (∑ p∈S,if p∣H then log p else 0)≤log H := by
  rw [←sum_filter]
  have q : S.filter (·∣H) ⊆ H.primeFactors := by
    intro p t
    obtain ⟨a,b⟩ := mem_filter.mp t
    exact Nat.mem_primeFactors.mpr ⟨f p a,b,h.ne'⟩
  have g := (prod_dvd_prod_of_subset _ _ (fun i : ℕ => i) q).trans (Nat.prod_primeFactors_dvd H)
  rw [← Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (f p (mem_filter.mp hp).1).ne_zero)]
  apply Real.log_le_log
  · exact prod_pos fun p hp => Nat.cast_pos.mpr (f p (mem_filter.mp hp).1).pos
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd h g

lemma difference (f : ∀ p∈S,p.Prime) {a b : ℕ} (lo : a<b) (hi : b≤H) :
    (∑ p∈S,if a%p=b%p then log p else 0) ≤ log H := by
  have q : 0<b-a := Nat.sub_pos_of_lt lo
  refine le_trans ?_ ((divisors f q).trans (Real.log_le_log (by exact_mod_cast q)
    (by exact_mod_cast (Nat.sub_le b a).trans hi)))
  apply sum_le_sum
  intro p hp
  simp only [← Nat.modEq_iff_dvd' lo.le,Nat.ModEq,le_refl]

lemma distinct (f : ∀ p∈S,p.Prime) {a b : ℕ} (ha : a≤H) (hb : b≤H) (d : a≠b) :
    (∑ p∈S,if a%p=b%p then log p else 0) ≤ log H := by
  rcases lt_or_gt_of_ne d with e|e
  · exact difference f e hb
  simpa only [eq_comm] using difference f e ha

lemma diagonal (h : ∀ i,0 ≤ m i) (a : ∑ i,m i≤1)
    (v : 0≤δ) (d : ∀ i,m i≤δ) : (∑ i,m i*m i) ≤ δ := by
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (d i) (h i)) ?_
  rw [←sum_mul]
  simpa using mul_le_mul_of_nonneg_right a v

lemma theta_nn (f : ∀ p∈S,p.Prime) : 0≤theta S := sum_nonneg fun p e => (f p e).log_pos.le

lemma mass_nn (f : ∀ p∈S,p.Prime) : 0 ≤ mass S :=
  sum_nonneg fun p e => div_nonneg (f p e).log_pos.le (Nat.cast_nonneg _)

lemma coll_nn (w : ∀ i,0 ≤ m i) (p : ℕ) (B : I → ℕ) : 0 ≤ collision m B p := by
  apply sum_nonneg
  intro i _
  exact sum_nonneg fun j _ => ite_nonneg (mul_nonneg (w i) (w j)) le_rfl

/-- The diagonal term costs at most the largest atom times the total log weight. -/
theorem gallagher (f : ∀ p∈S,p.Prime) (h : 0<H)
    (b : ∀ i,B i≤H) (j : Function.Injective B)
    (w : ∀ i,0 ≤ m i) (a : ∑ i,m i≤1) (v : 0≤δ) (d : ∀ i,m i≤δ) :
    (∑ p∈S,log p*collision m B p)≤log H+δ*theta S := by
  classical
  let g i n p := if B i%p=B n%p then log p else 0
  have h₁ : 0≤log H := Real.log_nonneg (by exact_mod_cast h)
  have e (i n : I) : (∑ p∈S,g i n p) ≤ log H + if i=n then theta S else 0 := by
    by_cases q : i=n
    · subst n
      simpa only [g,SigmaObsidianPin.certain,theta] using (le_add_of_nonneg_left h₁ :
        theta S≤log H+theta S)
    rw [SigmaObsidianPin.rejected q,add_zero]
    exact distinct f (b i) (b n) (j.ne q)
  have u : 0 ≤ ∑ i,m i := sum_nonneg fun i _ => w i
  calc
    _ = ∑ i,∑ n,(m i*m n)*(∑ p∈S,g i n p) := by
      simp only [collision,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro n _
      apply sum_congr rfl
      intro p _
      simp only [g,mul_ite,mul_zero,ite_mul,zero_mul,mul_comm (m i*m n)]
    _ ≤ ∑ i,∑ n,(m i*m n)*(log H + if i=n then theta S else 0) :=
      sum_le_sum fun i _ => sum_le_sum fun n _ =>
        mul_le_mul_of_nonneg_left (e i n) (mul_nonneg (w i) (w n))
    _ = (∑ i,m i)*(∑ i,m i)*log H + (∑ i,m i*m i)*theta S := by
      simp only [mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq,mem_univ,
        SigmaObsidianPin.certain,←sum_mul,←mul_sum]
    _ ≤ _ := add_le_add
      (by simpa using mul_le_mul_of_nonneg_right (mul_le_mul a a u zero_le_one) h₁)
      (mul_le_mul_of_nonneg_right (diagonal w a v d) (theta_nn f))

#print axioms theta
#print axioms mass
#print axioms collision
#print axioms divisors
#print axioms difference
#print axioms distinct
#print axioms diagonal
#print axioms theta_nn
#print axioms mass_nn
#print axioms coll_nn
#print axioms gallagher

end
end SigmaObsidianSieve

/-!
The larger sieve bounds the mass directed into arbitrary short lists
of residues, with a separate list for each prime.
-/
namespace SigmaObsidianSieve
noncomputable section
open Finset
open Real (log)
variable {I : Type} [Fintype I] {S : Finset ℕ} {H p : ℕ} {B : I → ℕ}
variable {m : I → ℝ} {δ η : ℝ} {F : ℕ → Finset ℕ}

def fiber (m : I → ℝ) (B : I → ℕ) (p r : ℕ) : ℝ :=
  ∑ i, if B i%p = r then m i else 0

def hit (m : I → ℝ) (B : I → ℕ) (p : ℕ) (F : Finset ℕ) : ℝ :=
  ∑ i, if B i%p ∈ F then m i else 0

lemma fiber_sum (m : I → ℝ) (B : I → ℕ) (p : ℕ) (G : Finset ℕ) :
    hit m B p G = ∑ r∈G,fiber m B p r := by
  unfold fiber hit
  rw [sum_comm]
  simp only [sum_ite_eq]

lemma fiber_sq (w : ∀ i,0 ≤ m i) (B : I → ℕ) (p : ℕ) (G : Finset ℕ) :
    (∑ r∈G,fiber m B p r ^2) ≤ collision m B p := by
  simp only [fiber,sq,sum_mul,mul_sum,collision]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  simp only [ite_mul,zero_mul,sum_ite_eq]
  by_cases h : B i%p=B j%p
  · simp only [h,SigmaObsidianPin.certain]
    split
    · exact (mul_comm (m j) (m i)).le
    exact mul_nonneg (w i) (w j)
  simp only [SigmaObsidianPin.rejected h,mul_zero,ite_self,le_refl]

theorem local_hit (w : ∀ i,0 ≤ m i) (B : I → ℕ) (p : ℕ) (G : Finset ℕ) :
    (hit m B p G)^2 ≤ (G.card:ℝ)*collision m B p := by
  rw [fiber_sum]
  exact le_trans (sq_sum_le_card_mul_sum_sq ..)
    (mul_le_mul_of_nonneg_left (fiber_sq w B p G) (Nat.cast_nonneg _))

theorem average_hit (f : ∀ p∈S,p.Prime) (h : 0<H)
    (b : ∀ i,B i≤H) (j : Function.Injective B)
    (w : ∀ i,0 ≤ m i) (a : ∑ i,m i≤1) (v : 0≤δ) (d : ∀ i,m i≤δ)
    (e : 0≤η) (r : ∀ p∈S,((F p).card:ℝ)≤η*p) :
    (∑ p∈S,log p/p*hit m B p (F p))^2 ≤ mass S * (η*(log H+δ*theta S)) := by
  have t : (∑ p∈S,η*(log p*collision m B p))≤η*(log H+δ*theta S) := by
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (gallagher f h b j w a v d) e
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t (mass_nn f))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun p hp => div_nonneg (f p hp).log_pos.le (Nat.cast_nonneg _)
  · exact fun p hp => mul_nonneg e (mul_nonneg (f p hp).log_pos.le (coll_nn w _ _))
  intro p hp
  have n : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr (f p hp).ne_zero
  rw [mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((local_hit w B p (F p)).trans (mul_le_mul_of_nonneg_right (r p hp) (coll_nn w _ _)))
    (sq_nonneg _)) ?_
  exact le_of_eq (by field_simp)

#print axioms fiber
#print axioms hit
#print axioms fiber_sum
#print axioms fiber_sq
#print axioms local_hit
#print axioms average_hit

end
end SigmaObsidianSieve

/-!
Estimate the log-weight of repeated forbidden roots at a fixed time,
separating small lists of earlier roots from short positive translations.
-/
namespace SigmaObsidianSieve
noncomputable section
open Finset
open Real (log)
open scoped Classical

variable {I : Type} [Fintype I] {S : Finset ℕ} {P H k : ℕ} {B : I → ℕ}
variable {m : I → ℝ} {δ η : ℝ} {F : ℕ → Finset ℕ}
variable {D : I → ℕ → Prop} {c : I → Fin k → ℕ}

def weight (S : Finset ℕ) (D : ℕ → Prop) : ℝ :=
  ∑ p∈S, if D p then log p/p else 0

def quota (S : Finset ℕ) (P H k : ℕ) (δ η : ℝ) : ℝ :=
  Real.sqrt (mass S * (η*(log H+δ*theta S))) + k*(log H/P)

lemma recent_one (f : ∀ p∈S,p.Prime) (p₀ : 0<P) (q : ∀ p∈S,P≤p)
    {b : ℕ} (h : 0<b) (e : b≤H) :
    weight S (fun p => p∣b) ≤ log H/P := by
  have n : (0:ℝ)<P := by exact_mod_cast p₀
  refine le_trans ?_ (div_le_div_of_nonneg_right ((divisors f h).trans
    (Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast e))) n.le)
  rw [sum_div]
  apply sum_le_sum
  intro p hp
  by_cases y : p∣b
  · simp only [SigmaObsidianPin.chosen y]
    exact div_le_div_of_nonneg_left (f p hp).log_pos.le n (by exact_mod_cast q p hp)
  simp only [SigmaObsidianPin.rejected y,zero_div,le_refl]

lemma recent (f : ∀ p∈S,p.Prime) (p₀ : 0<P) (q : ∀ p∈S,P≤p)
    {b : Fin k → ℕ} (h : ∀ j,0<b j) (e : ∀ j,b j≤H) :
    weight S (fun p => ∃ j,p∣b j) ≤ k*(log H/P) := by
  calc
    _ ≤ ∑ j,weight S (fun p => p∣b j) := by
      unfold weight
      rw [sum_comm]
      apply sum_le_sum
      intro p hp
      have nn (j : Fin k) (_ : j∈univ) :
          (0:ℝ) ≤ @ite ℝ (p∣b j) (Classical.propDecidable _) (log p/p) 0 :=
        by split; exacts [div_nonneg (f p hp).log_pos.le (Nat.cast_nonneg _),le_rfl]
      split
      · next t =>
        obtain ⟨j,jp⟩ := t
        have l := single_le_sum nn (mem_univ j)
        simpa only [SigmaObsidianPin.chosen jp] using l
      exact sum_nonneg nn
    _ ≤ ∑ _j : Fin k, log H/P := sum_le_sum fun j _ => recent_one f p₀ q (h j) (e j)
    _ = _ := by simp

lemma weighted_hit (S : Finset ℕ) (m : I → ℝ) (B : I → ℕ) (F : ℕ → Finset ℕ) :
    (∑ i,m i*weight S (fun p => B i%p ∈ F p)) =
      ∑ p∈S,log p/p*hit m B p (F p) := by
  simp only [weight,hit,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp only [mul_comm (_/_:ℝ)]

theorem weight_nn (f : ∀ p∈S,p.Prime) (C : ℕ → Prop) : 0 ≤ weight S C :=
  sum_nonneg fun p hp => ite_nonneg (div_nonneg (f p hp).log_pos.le (Nat.cast_nonneg _)) le_rfl

theorem either_bound (f : ∀ p∈S,p.Prime) {C C₁ C₂ : ℕ → Prop}
    (h : ∀ p∈S,C p → C₁ p ∨ C₂ p) : weight S C ≤ weight S C₁ + weight S C₂ := by
  unfold weight
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have n := div_nonneg (f p hp).log_pos.le (Nat.cast_nonneg p : (0:ℝ)≤p)
  split_ifs <;> first | positivity | grind

/-- Arbitrary past and arbitrary recent biases. Only the current bias must be injective. -/
theorem duplicates (f : ∀ p∈S,p.Prime) (p₀ : 0<P) (q : ∀ p∈S,P≤p)
    (h : 0<H) (b : ∀ i,B i≤H) (j : Function.Injective B)
    (w : ∀ i,0 ≤ m i) (a : ∑ i,m i≤1) (v : 0≤δ) (d : ∀ i,m i≤δ)
    (e : 0≤η) (r : ∀ p∈S,((F p).card:ℝ)≤η*p)
    (g : ∀ i t,0<c i t) (l : ∀ i t,c i t≤H)
    (u : ∀ i,∀ p∈S,D i p → B i%p∈F p ∨ ∃ t,p∣c i t) :
    (∑ i,m i*weight S (D i)) ≤ quota S P H k δ η := by
  let Y (i : I) (p : ℕ) := B i%p ∈ F p
  have n : 0≤log H := Real.log_nonneg (by exact_mod_cast h)
  calc
    _ ≤ ∑ i,m i*(weight S (Y i) + k*(log H/P)) := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        ((either_bound f (u i)).trans (add_le_add le_rfl (recent f p₀ q (g i) (l i)))) (w i)
    _ = (∑ p∈S,log p/p*hit m B p (F p)) + (∑ i,m i)*(k*(log H/P)) := by
      simp only [Y,mul_add,sum_add_distrib,←sum_mul,weighted_hit]
    _ ≤ _ := add_le_add (Real.le_sqrt_of_sq_le (average_hit f h b j w a v d e r))
      (by simpa using mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (k:ℝ)*(log H/P)))

#print axioms weight
#print axioms quota
#print axioms recent_one
#print axioms recent
#print axioms weighted_hit
#print axioms weight_nn
#print axioms either_bound
#print axioms duplicates

end
end SigmaObsidianSieve

/-!
Weighted lower bound for root counts with a separate observation
horizon for each prime. All expectations are finite sums.
-/
namespace SigmaObsidianSieve
noncomputable section
open Finset
open Real (log)
open scoped Classical

variable {I : Type} [Fintype I] {S : Finset ℕ} {P H k : ℕ} {B : I → ℕ}
variable {m : I → ℝ} {δ η ε : ℝ} {F : ℕ → Finset ℕ}
variable {D : I → ℕ → Prop} {c : I → Fin k → ℕ}

def mark (C : Prop) : ℝ := if C then 1 else 0
def prob (m : I → ℝ) (C : I → Prop) := ∑ i,m i*mark (C i)

@[simp] theorem mark_pos {C : Prop} (h : C) : mark C=1 := SigmaObsidianPin.chosen h
@[simp] theorem mark_neg {C : Prop} (h : ¬C) : mark C=0 := SigmaObsidianPin.rejected h
theorem mark_nn (C : Prop) : 0 ≤ mark C := by unfold mark; split <;> simp

def stalled (R : ℕ → ℕ) (L : ℝ) (t : ℕ) : Prop :=
  (R t:ℝ)≤L ∧ R t = R (t+1)

theorem count {n : ℕ} {R : ℕ → ℕ} {L : ℝ}
    (h : Monotone R) (l : 0≤L) :
    (n:ℝ) * mark ((R n:ℝ)≤L) ≤ L + ∑ t∈range n,mark (stalled R L t) := by
  by_cases r : (R n:ℝ)≤L
  · rw [mark_pos r,mul_one]
    refine le_trans ?_ (add_le_add_left r _)
    have step (t : ℕ) (j : t<n) :
        (1:ℝ) ≤ ((R (t+1):ℝ) - R t) + mark (stalled R L t) := by
      rcases (h (Nat.le_succ t)).eq_or_lt with eq|lt
      · rw [mark_pos (show stalled R L t from
          ⟨le_trans (by exact_mod_cast h j.le) r,eq⟩),eq]
        simp
      have z : (R t:ℝ)+1≤R (t+1) := by exact_mod_cast lt
      linarith [mark_nn (stalled R L t)]
    have a := sum_le_sum (s := range n) (fun t ht => step t (mem_range.mp ht))
    rw [sum_add_distrib,sum_range_sub (fun t => (R t:ℝ))] at a
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at a
    linarith [Nat.cast_nonneg (α := ℝ) (R 0)]
  rw [mark_neg r,mul_zero]
  exact add_nonneg l (sum_nonneg fun _ _ => mark_nn _)

theorem telescope {n : ℕ} {R : I → ℕ → ℕ} {L : ℝ} {D₀ : I → Prop}
    (h : ∀ i,Monotone (R i)) (l : 0≤L) (m₀ : ∀ i,0 ≤ m i) (m₁ : ∑ i,m i≤1)
    (s : ∀ t<n,prob m (fun i => stalled (R i) L t) ≤ prob m D₀) :
    (n:ℝ)*prob m (fun i => (R i n:ℝ)≤L) ≤ L+n*prob m D₀ := by
  calc
    _ = ∑ i,m i*(n * mark ((R i n:ℝ)≤L)) := by
      unfold prob
      simp only [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i,m i*(L + ∑ t∈range n,mark (stalled (R i) L t)) :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (count (h i) l) (m₀ i))
    _ = (∑ i,m i)*L + ∑ t∈range n,prob m (fun i => stalled (R i) L t) := by
      simp only [prob,mul_add,mul_sum,sum_add_distrib,←sum_mul]
      rw [sum_comm]
    _ ≤ _ := by
      apply add_le_add
      · simpa using mul_le_mul_of_nonneg_right m₁ l
      simpa using (sum_le_sum (s := range n) (fun t ht => s t (mem_range.mp ht)))

lemma prob_sum (a : ∑ i,m i=1) (C : I → Prop) :
    prob m C+prob m (fun i => ¬C i) = 1 := by
  unfold prob
  rw [←sum_add_distrib,←a]
  apply sum_congr rfl
  intro i _
  by_cases t : C i <;> simp [mark,t]

lemma prob_weight (S : Finset ℕ) (m : I → ℝ) (D : I → ℕ → Prop) :
    (∑ p∈S,log p/p * prob m (fun i => D i p)) = ∑ i,m i*weight S (D i) := by
  simp only [weight,prob,mark,mul_sum,mul_ite,mul_zero,mul_one]
  rw [sum_comm]
  simp only [mul_comm (_/_:ℝ)]

def Settled (S : Finset ℕ) (m : I → ℝ) (D : I → ℕ → Prop)
    (R : I → ℕ → ℕ → ℕ) (n : ℕ → ℕ) (η : ℝ) : Prop :=
  ∀ p∈S,∀ t<n p,
    prob m (fun i => stalled (R i p) (η*p) t) ≤ prob m (fun i => D i p)

theorem roots {R : I → ℕ → ℕ → ℕ} {n : ℕ → ℕ} {C : ℝ}
    (f : ∀ p∈S,p.Prime) (w : ∀ i,0 ≤ m i) (a : ∑ i,m i=1) (e : 0≤η)
    (n₀ : ∀ p∈S,0<n p) (n₁ : ∀ p∈S,η*p≤(n p:ℝ)*ε)
    (r : ∀ i,∀ p∈S,Monotone (R i p)) (s : Settled S m D R n η)
    (c₀ : (∑ i,m i*weight S (D i)) ≤ C) :
    (1-ε)*mass S-C ≤ (∑ p∈S,log p/p*prob m (fun i => η*p<(R i p (n p):ℝ))) := by
  have b (p : ℕ) (hp : p∈S) : 1-ε ≤ prob m (fun i => η*p<(R i p (n p):ℝ)) +
      prob m (fun i => D i p) := by
    have t := telescope (fun i => r i p hp) (mul_nonneg e (Nat.cast_nonneg _)) w a.le (s p hp)
    have g : prob m (fun i => (R i p (n p):ℝ)≤η*p) ≤ ε+prob m (fun i => D i p) := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ)<n p by exact_mod_cast n₀ p hp)
      rw [mul_add]
      exact t.trans (add_le_add (n₁ p hp) le_rfl)
    have z := prob_sum a (fun i => (R i p (n p):ℝ)≤η*p)
    simp only [not_le] at z
    linarith
  rw [sub_le_iff_le_add,mul_comm]
  refine le_trans ?_ (add_le_add le_rfl c₀)
  rw [←prob_weight,←sum_add_distrib]
  unfold mass
  rw [sum_mul]
  apply sum_le_sum
  intro p hp
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (b p hp) (div_nonneg (f p hp).log_pos.le (Nat.cast_nonneg _))

/-- One class of affine words with common products, conditional on the earlier history.
Weights may have total mass less than one, allowing exceptional words to be discarded. -/
structure Class (S : Finset ℕ) (H k : ℕ) (δ η : ℝ) where
  alphabet : Type
  [finite : Fintype alphabet]
  B : alphabet → ℕ
  m : alphabet → ℝ
  c : alphabet → Fin k → ℕ
  F : ℕ → Finset ℕ
  D : alphabet → ℕ → Prop
  bounded : ∀ i,B i≤H
  unique : Function.Injective B
  nn : ∀ i,0 ≤ m i
  subprob : ∑ i,m i≤1
  atom : ∀ i,m i≤δ
  lists : ∀ p∈S,((F p).card:ℝ)≤η*p
  pos : ∀ i t,0<c i t
  short : ∀ i t,c i t≤H
  dup : ∀ i,∀ p∈S,D i p → B i%p∈F p ∨ ∃ t,p∣c i t

attribute [instance] Class.finite

def Class.cost (y : Class S H k δ η) := ∑ i,y.m i*weight S (y.D i)

theorem Class.estimate (y : Class S H k δ η)
    (f : ∀ p∈S,p.Prime) (p₀ : 0<P) (q : ∀ p∈S,P≤p)
    (h : 0<H) (v : 0≤δ) (e : 0≤η) :
    y.cost ≤ quota S P H k δ η :=
  duplicates f p₀ q h y.bounded y.unique y.nn y.subprob v y.atom e y.lists y.pos y.short y.dup

/-- The expected weight of moduli with at least a prescribed fraction of roots.
The loss due to an exceptional mass ε₀ is charged separately. -/
theorem weighted_roots {J : Type} [Fintype J] {ρ : J → ℝ} {ε₀ : ℝ}
    {R : I → ℕ → ℕ → ℕ} {n : ℕ → ℕ}
    (f : ∀ p∈S,p.Prime) (p₀ : 0<P) (q : ∀ p∈S,P≤p)
    (h : 0<H) (v : 0≤δ) (e : 0≤η)
    (w : ∀ i,0 ≤ m i) (a : ∑ i,m i=1)
    (n₀ : ∀ p∈S,0<n p) (n₁ : ∀ p∈S,η*p≤(n p:ℝ)*ε)
    (r : ∀ i,∀ p∈S,Monotone (R i p)) (s : Settled S m D R n η)
    (y : J → Class S H k δ η) (w₀ : ∀ t,0 ≤ ρ t) (a₀ : ∑ t,ρ t≤1)
    (g : (∑ i,m i*weight S (D i)) ≤ ε₀*mass S + ∑ t,ρ t*(y t).cost) :
    (1-ε-ε₀)*mass S - quota S P H k δ η ≤
      (∑ p∈S,log p/p*prob m (fun i => η*p<(R i p (n p):ℝ))) := by
  have u : 0 ≤ quota S P H k δ η := by
    have z : 0 ≤ log H := Real.log_nonneg (by exact_mod_cast h)
    unfold quota
    positivity
  have z : (∑ t,ρ t*(y t).cost) ≤ quota S P H k δ η := by
    refine le_trans (sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left
      ((y t).estimate f p₀ q h v e) (w₀ t))) ?_
    rw [←sum_mul]
    simpa using mul_le_mul_of_nonneg_right a₀ u
  refine le_trans ?_ (roots f w a e n₀ n₁ r s (g.trans (add_le_add le_rfl z)))
  exact le_of_eq (by ring)

#print axioms mark
#print axioms prob
#print axioms count
#print axioms telescope
#print axioms prob_sum
#print axioms prob_weight
#print axioms roots
#print axioms Class.cost
#print axioms Class.estimate
#print axioms weighted_roots

end
end SigmaObsidianSieve

/-!
Transport forbidden roots to a common terminal time.  Truncating the earlier
set by its size permits a single bound for all possible lengths of history.
-/
namespace SigmaObsidianSieve
noncomputable section
open Finset
open scoped Classical

structure Walk (p : ℕ) where
  move : ℕ → ℕ → ZMod p → ZMod p
  single : ∀ a t, move a a t=t
  follow : ∀ {a b c},a≤b → b≤c → ∀ t, move b c (move a b t) = move a c t
  inject : ∀ {a b},a≤b → Function.Injective (move a b)

variable {p a b c k : ℕ} {L : ℝ} (W : Walk p)

def Walk.roots (a b : ℕ) : Finset (ZMod p) := (Icc a b).image (fun i => W.move i b 0)

def Walk.number (a b : ℕ) : ℕ := (W.roots a b).card

theorem Walk.origin {x : ZMod p} (i : x∈W.roots a b) :
    ∃ j,a≤j ∧ j≤b ∧ W.move j b 0=x := by
  obtain ⟨j,s,t⟩ := mem_image.mp i
  exact ⟨j,(mem_Icc.mp s).1,(mem_Icc.mp s).2,t⟩

theorem Walk.nested (ab : a≤b) (c : ℕ) : W.roots b c ⊆ W.roots a c := by
  intro x i
  obtain ⟨j,n,m,r⟩ := W.origin i
  exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨ab.trans n,m⟩,r⟩

theorem Walk.later (a : ℕ) (bc : b≤c) :
    (W.roots a b).image (W.move b c) ⊆ W.roots a c := by
  intro x i
  obtain ⟨y,h,rfl⟩ := mem_image.mp i
  obtain ⟨j,n,m,rfl⟩ := W.origin h
  exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨n,m.trans bc⟩,(W.follow m bc _).symm⟩

theorem Walk.increases (a : ℕ) : Monotone (W.number a) := by
  intro b c bc
  have u := card_le_card (W.later a bc)
  rw [card_image_of_injective _ (W.inject bc)] at u
  exact u

theorem Walk.duplicate (ab : a≤b+1) (h : W.number a b=W.number a (b+1)) :
    ∃ j,a≤j ∧ j≤b ∧ W.move j (b+1) 0=0 := by
  have t := W.later a (Nat.le_succ b)
  have e := eq_of_subset_of_card_le t (by
    rw [card_image_of_injective _ (W.inject (Nat.le_succ b))]
    exact h.ge)
  have i : 0 ∈ W.roots a (b+1) :=
    mem_image.mpr ⟨b+1,mem_Icc.mpr ⟨ab,le_rfl⟩,W.single _ _⟩
  rw [←e] at i
  obtain ⟨y,u,z⟩ := mem_image.mp i
  obtain ⟨j,q,r,rfl⟩ := W.origin u
  exact ⟨j,q,r,(W.follow r (Nat.le_succ b) 0).symm.trans z⟩

theorem Walk.excludes {x : ℕ → ZMod p} (h : ∀ j,a≤j → j≤b → W.move j b (x j)=x b)
    (z : ∀ j,a≤j → j≤b → x j≠0) : x b∉W.roots a b := by
  intro i
  obtain ⟨j,q,r,t⟩ := W.origin i
  exact z j q r (W.inject r ((h j q r).trans t.symm))

theorem Walk.short (c : ℕ) (l : 0≤L) : ∃ a,(W.number a c:ℝ)≤L := by
  refine ⟨c+1,?_⟩
  simpa [Walk.number,Walk.roots,Icc_eq_empty_of_lt (Nat.lt_succ_self c)] using l

/-- Earliest admissible start, taking the empty interval if necessary. -/
def Walk.initial (c : ℕ) (l : 0≤L) := Nat.find (W.short c l)

def Walk.targets (c A : ℕ) (l : 0≤L) :=
  (W.roots (W.initial c l) c).image (fun z => (-(A:ZMod p)*z).val)

theorem Walk.card (c A : ℕ) (l : 0≤L) : ((W.targets c A l).card:ℝ)≤L := by
  have h : (W.number (W.initial c l) c : ℝ) ≤ L := Nat.find_spec (W.short c l)
  refine le_trans ?_ h
  exact_mod_cast (card_image_le :
    (W.targets c A l).card ≤ (W.roots (W.initial c l) c).card)

/-- Some possible start gives a duplicate with few distinct earlier roots. -/
def Walk.event (L : ℝ) (b : ℕ) : Prop :=
  ∃ a,a≤b ∧ stalled (W.number a) L b

theorem Walk.decompose {A B d : ℕ} {v : Fin k → ℕ}
    (U : Walk p) (l : 0≤L) (bc : c≤b)
    (past : ∀ j,j≤c → W.move j c 0=U.move j c 0)
    (action : ∀ z,(d:ZMod p)*W.move c (b+1) z=(A:ZMod p)*z+B)
    (recent : ∀ j,c<j → j≤b → W.move j (b+1) 0=0 → ∃ t,p∣v t)
    (h : W.event L b) : B%p∈U.targets c A l ∨ ∃ t,p∣v t := by
  obtain ⟨a,ab,sm,eq⟩ := h
  obtain ⟨j,r,t,z⟩ := W.duplicate (ab.trans (Nat.le_succ b)) eq
  rcases le_or_gt j c with u|u
  · left
    have g : U.roots a c=W.roots a c := by
      apply image_congr
      intro j hj
      exact (past j (mem_Icc.mp hj).2).symm
    have ga : (U.number a c:ℝ)≤L := by
      unfold Walk.number
      rw [g]
      exact le_trans (by exact_mod_cast W.increases a bc) sm
    have y : U.initial c l≤a := Nat.find_min' (U.short c l) ga
    have w : W.move j c 0∈U.roots (U.initial c l) c :=
      mem_image.mpr ⟨j,mem_Icc.mpr ⟨y.trans r,u⟩,(past j u).symm⟩
    refine mem_image.mpr ⟨_,w,?_⟩
    have q := action (W.move j c 0)
    rw [W.follow u (bc.trans (Nat.le_succ b)),z,mul_zero] at q
    rw [neg_mul,neg_eq_of_add_eq_zero_right q.symm,ZMod.val_natCast]
  exact Or.inr (recent j u t z)

def Walk.file (S : Finset ℕ) (I : Type) [Fintype I] (H k : ℕ) (δ η : ℝ)
    (U : ∀ p,Walk p) (W : I → ∀ p,Walk p) (b c A d : ℕ) (bc : c≤b)
    (B : I → ℕ) (v : I → Fin k → ℕ) (m : I → ℝ)
    (past : ∀ i,∀ p∈S,∀ j,j≤c → (W i p).move j c 0=(U p).move j c 0)
    (action : ∀ i,∀ p∈S,∀ z,(d:ZMod p)*(W i p).move c (b+1) z=(A:ZMod p)*z+B i)
    (recent : ∀ i,∀ p∈S,∀ j,c<j → j≤b → (W i p).move j (b+1) 0=0 → ∃ t,p∣v i t)
    (bounded : ∀ i,B i≤H) (unique : Function.Injective B)
    (nn : ∀ i,0 ≤ m i) (subprob : ∑ i,m i≤1) (atom : ∀ i,m i≤δ)
    (pos : ∀ i t,0<v i t) (short : ∀ i t,v i t≤H)
    (e : 0≤η) : Class S H k δ η where
  alphabet := I
  B := B
  m := m
  c := v
  F := fun p => (U p).targets c A (mul_nonneg e (Nat.cast_nonneg p))
  D := fun i p => (W i p).event (η*p) b
  bounded := bounded
  unique := unique
  nn := nn
  subprob := subprob
  atom := atom
  lists := fun p _ => (U p).card c A _
  pos := pos
  short := short
  dup := fun i p hp => (W i p).decompose (U p) _ bc (past i p hp) (action i p hp)
    (recent i p hp)

variable {S : Finset ℕ} {I : Type} [Fintype I] {m : I → ℝ}
    {Y : I → ∀ p,Walk p} {η : ℝ} {n : ℕ → ℕ}

def Stationary (S : Finset ℕ) (m : I → ℝ) (Y : I → ∀ p,Walk p)
    (η : ℝ) (b : ℕ) (n : ℕ → ℕ) :=
  ∀ p∈S,∀ t<n p,
    prob m (fun i => stalled ((Y i p).number 0) (η*p) t) =
    prob m (fun i => stalled ((Y i p).number (b-t)) (η*p) b)

lemma prob_le (nn : ∀ i,0 ≤ m i) {C D : I → Prop} (h : ∀ i,C i → D i) :
    prob m C≤prob m D := by
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (nn i)
  by_cases g : C i
  · rw [mark_pos g,mark_pos (h i g)]
  rw [mark_neg g]
  exact mark_nn _

theorem stationary_settled (nn : ∀ i,0 ≤ m i) (s : Stationary S m Y η b n) :
    Settled S m (fun i p => (Y i p).event (η*p) b) (fun i p => (Y i p).number 0) n η := by
  intro p hp t ht
  rw [s p hp t ht]
  exact prob_le nn fun i h => ⟨b-t,Nat.sub_le _ _,h⟩

#print axioms Walk.roots
#print axioms Walk.increases
#print axioms Walk.duplicate
#print axioms Walk.excludes
#print axioms Walk.targets
#print axioms Walk.card
#print axioms Walk.decompose
#print axioms Walk.file
#print axioms Stationary
#print axioms stationary_settled

end
end SigmaObsidianSieve

/-!
Recover a finite word from the linear coefficient and translation
of its composite affine map.
-/

namespace SigmaObsidianInject
section
open List

variable {s : ℕ → ℕ} {w v : List ℕ} {x y z u : ℕ}

def A (s : ℕ → ℕ) (w : List ℕ) := (w.map s).prod

def B (s : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | c::w => c*(A s w*(s c-1)+B s w)

/-- At a step with cofactor c the other factor is coprime to all subsequent cofactors. -/
inductive Trace (s : ℕ → ℕ) : List ℕ → ℕ → ℕ → Prop
  | nil (x : ℕ) : Trace s [] x x
  | cons {c a b y : ℕ} {w : List ℕ} (large : 1<c) (clean : a.Coprime w.prod)
      (step : b+1=s c*(a+1)) (tail : Trace s w b y) :
      Trace s (c::w) (c*a) y

@[simp] lemma A_nil (s : ℕ → ℕ) : A s []=1 := rfl
@[simp] lemma A_cons (s : ℕ → ℕ) (c : ℕ) (w : List ℕ) : A s (c::w)=s c*A s w := by
  simp [A]

theorem Trace.info (h : Trace s w x y) :
    0<w.prod ∧ 0<A s w ∧ w.prod*y=A s w*x+B s w := by
  induction h with
  | nil x => simp [B]
  | @cons c a b y w large _ step _ ih =>
    obtain ⟨d,e,j⟩ := ih
    have n : 0<s c := by by_contra! t; simp [Nat.eq_zero_of_le_zero t] at step
    have v : b=s c*a+(s c-1) := by rw [Nat.mul_add,Nat.mul_one] at step; omega
    rw [List.prod_cons,A_cons,B]
    refine ⟨by positivity,by positivity,?_⟩
    rw [mul_assoc,j,v]
    ring

lemma Trace.leading {c a : ℕ} (h : Trace s (c::w) a y) : Nat.gcd a (c::w).prod=c := by
  cases h with
  | cons _ e _ _ => rw [prod_cons,Nat.gcd_mul_left,e.gcd_eq_one,mul_one]

lemma recover (h : Trace s w x y) (g : Trace s v u z)
    (d : w.prod=v.prod) (a : A s w=A s v) (b : B s w=B s v)
    (r : w.prod.Coprime (A s w)) : Nat.gcd x w.prod=Nat.gcd u v.prod := by
  have e : A s w*x+B s w ≡ A s w*u+B s w [MOD w.prod] := by
    have l := g.info.2.2
    rw [← d,← a,← b] at l
    rw [←h.info.2.2,←l]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)).symm
  rw [←d]
  exact (Nat.ModEq.cancel_left_of_coprime r.gcd_eq_one (Nat.ModEq.add_right_cancel' _ e)).gcd_eq

lemma exact_word (h : Trace s w x y) (g : Trace s v u z)
    (d : w.prod=v.prod) (a : A s w=A s v) (b : B s w=B s v)
    (r : w.prod.Coprime (A s w)) : w=v := by
  induction w generalizing v x y u z with
  | nil =>
    cases v with
    | nil => rfl
    | cons c v =>
      have q := recover h g d a b r
      rw [g.leading,prod_nil,Nat.gcd_one_right] at q
      cases g with
      | cons l _ _ _ => omega
  | cons c w ih =>
    cases v with
    | nil =>
      have q := recover h g d a b r
      rw [h.leading,prod_nil,Nat.gcd_one_right] at q
      cases h with
      | cons l _ _ _ => omega
    | cons e v =>
      have q := recover h g d a b r
      rw [h.leading,g.leading] at q
      subst e
      cases h with
      | @cons _ a₁ b₁ _ _ l _ t h =>
        cases g with
        | cons _ _ _ g =>
          have n : 0<s c := by by_contra! q; simp [Nat.eq_zero_of_le_zero q] at t
          have k := Nat.zero_lt_of_lt l
          rw [prod_cons,prod_cons] at d
          rw [A_cons,A_cons] at a
          have ea := Nat.eq_of_mul_eq_mul_left n a
          rw [B,B,ea] at b
          have eb := Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left k b)
          rw [prod_cons,A_cons,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right] at r
          have j := ih h g (Nat.eq_of_mul_eq_mul_left k d) ea eb
            (Nat.coprime_mul_iff_right.mp r.2).2
          rw [j]

/-- A reduced common slope determines the two products; the translation recovers every letter. -/
theorem inject (h : Trace s w x y) (g : Trace s v u z)
    (r : w.prod.Coprime (A s w)) (t : v.prod.Coprime (A s v))
    (a : A s w*v.prod=A s v*w.prod) (b : B s w*v.prod=B s v*w.prod) : w=v := by
  have i : w.prod∣v.prod := r.dvd_of_dvd_mul_left (by rw [a]; exact dvd_mul_left ..)
  have j : v.prod∣w.prod := t.dvd_of_dvd_mul_left (by rw [←a]; exact dvd_mul_left ..)
  have e := Nat.dvd_antisymm i j
  rw [←e] at a b
  exact exact_word h g e (Nat.eq_of_mul_eq_mul_right h.info.1 a)
    (Nat.eq_of_mul_eq_mul_right h.info.1 b) r

theorem B_injective {I : Type} {W : I → List ℕ} {x y : I → ℕ}
    (h : ∀ i,Trace s (W i) (x i) (y i))
    (f : Function.Injective W) (r : ∀ i,(W i).prod.Coprime (A s (W i)))
    (c : ∀ i j,(W i).prod=(W j).prod) (t : ∀ i j,A s (W i)=A s (W j)) :
    Function.Injective fun i => B s (W i) := by
  intro i j b
  exact f (exact_word (h i) (h j) (c i j) (t i j) b (r i))

theorem size {T : ℕ} (h : ∀ c∈w,c ≤ T ∧ s c ≤ T) :
    B s w + A s w ≤ (T*(T+1))^w.length := by
  induction w with
  | nil => simp [B]
  | cons c w ih =>
    obtain ⟨a,b⟩ := h c (by simp)
    rw [B,A_cons,length_cons,pow_succ']
    refine le_trans ?_ (Nat.mul_le_mul_left _ (ih (fun i hi => h i (mem_cons_of_mem _ hi))))
    calc
      _ ≤ T*(A s w*T+B s w)+T*A s w := Nat.add_le_add
        (Nat.mul_le_mul a (Nat.add_le_add_right (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans b)) _))
        (Nat.mul_le_mul_right _ b)
      _ ≤ _ := by nlinarith [Nat.zero_le (T*T*B s w)]

theorem positive (h : Trace s w x y) (g : ∀ c∈w,1<s c) (d : w ≠ []) : 0 < B s w := by
  cases h with
  | nil => contradiction
  | @cons c a b y w l _ _ t =>
    rw [B]
    exact Nat.mul_pos (Nat.zero_lt_of_lt l)
      (Nat.add_pos_left (Nat.mul_pos t.info.2.1 (Nat.sub_pos_of_lt (g c (by simp)))) _)

#print axioms A
#print axioms B
#print axioms Trace.nil
#print axioms Trace.cons
#print axioms A_nil
#print axioms A_cons
#print axioms Trace.info
#print axioms Trace.leading
#print axioms recover
#print axioms exact_word
#print axioms inject
#print axioms B_injective
#print axioms size
#print axioms positive

end
end SigmaObsidianInject

/-!
From an affine recurrence to the local hypotheses of the sieve.
-/
namespace SigmaObsidianSieve
noncomputable section
open Finset SigmaObsidianInject
open scoped Classical

variable {p t n k T : ℕ} {s e : ℕ → ℕ}

def word (e : ℕ → ℕ) (t : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => e t :: word e (t+1) n

theorem word_length (e : ℕ → ℕ) (t n : ℕ) : (word e t n).length=n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [word,List.length_cons,ih]

theorem word_mem {a : ℕ} (h : a∈word e t n) :
    ∃ j,t≤j ∧ j<t+n ∧ e j=a := by
  induction n generalizing t with
  | zero => simp [word] at h
  | succ n ih =>
    rw [word,List.mem_cons] at h
    rcases h with rfl|h
    · exact ⟨t,le_rfl,by omega,rfl⟩
    obtain ⟨j,u,v,w⟩ := ih h
    exact ⟨j,by omega,by omega,w⟩

def Walk.affine (W : Walk p) (s e : ℕ → ℕ) :=
  ∀ t z,(e t:ZMod p)*W.move t (t+1) z =
    (s (e t):ZMod p)*z + (e t:ZMod p)*((s (e t)-1:ℕ):ZMod p)

theorem Walk.action {W : Walk p} (g : W.affine s e) (t n : ℕ) (z : ZMod p) :
    ((word e t n).prod : ZMod p)*W.move t (t+n) z =
      (A s (word e t n):ZMod p)*z + B s (word e t n) := by
  induction n generalizing t z with
  | zero => simp [word,B,W.single]
  | succ n ih =>
    have j := ih (t+1) (W.move t (t+1) z)
    rw [W.follow (Nat.le_succ t) (Nat.le_add_right _ _)] at j
    rw [show t+n.succ=t+1+n by omega,word,List.prod_cons,A_cons,B]
    simp only [Nat.cast_add,Nat.cast_mul]
    rw [mul_assoc,j]
    linear_combination (A s (word e (t+1) n):ZMod p) * g t z

theorem Walk.bias_dvd {W : Walk p} (g : W.affine s e)
    (z : W.move t (t+n) 0=0) : p∣B s (word e t n) := by
  rw [←ZMod.natCast_eq_zero_iff]
  have q := W.action g t n 0
  simpa only [z,mul_zero,zero_add] using q.symm

theorem bias_bounds {i j : ℕ} (u : ∀ a,i≤a → a<j →
      1<e a ∧ e a≤T ∧ 1<s (e a) ∧ s (e a)≤T)
    (w : i≤t) (d : t+n≤j) (h : 0<n) (r : n≤k) :
    0<B s (word e t n) ∧ B s (word e t n)≤(T*(T+1))^k := by
  have b (a : ℕ) (l : a ∈ word e t n) : 1<a ∧ a≤T ∧ 1<s a ∧ s a≤T := by
    obtain ⟨m,y,z,rfl⟩ := word_mem l
    exact u m (w.trans y) (lt_of_lt_of_le z d)
  have g := size (w := word e t n) (fun a ha => And.intro (b a ha).2.1 (b a ha).2.2.2)
  rw [word_length] at g
  obtain ⟨p,q,v,_⟩ := u t w (by omega)
  constructor
  · cases n with
    | zero => omega
    | succ n =>
      rw [word,B]
      have a : 0<A s (word e (t+1) n) := by
        unfold A
        apply List.prod_pos
        intro a ha
        obtain ⟨z,j,rfl⟩ := List.mem_map.mp ha
        exact Nat.zero_lt_of_lt (b z (by rw [word]; exact List.mem_cons_of_mem _ j)).2.2.1
      exact Nat.mul_pos (Nat.zero_lt_of_lt p)
        (Nat.add_pos_left (Nat.mul_pos a (Nat.sub_pos_of_lt v)) _)
  have ht : 0<T := (Nat.zero_lt_of_lt p).trans_le q
  exact le_trans ((Nat.le_add_right _ _).trans g) (Nat.pow_le_pow_right (by positivity) r)

structure Window (S : Finset ℕ) (s : ℕ → ℕ) (T b c k : ℕ) (δ : ℝ) where
  index : Type
  [finite : Fintype index]
  m : index → ℝ
  nn : ∀ i,0 ≤ m i
  small : ∑ i,m i≤1
  atom : ∀ i,m i≤δ
  past : ∀ p,Walk p
  Y : index → ∀ p,Walk p
  history : ∀ i,∀ p∈S,∀ j,j≤c → (Y i p).move j c 0=(past p).move j c 0
  letters : index → ℕ → ℕ
  bounds : ∀ i a,c≤a → a<b+1 → 1<letters i a ∧ letters i a≤T ∧
    1<s (letters i a) ∧ s (letters i a)≤T
  affine : ∀ i,∀ p∈S,(Y i p).affine s (letters i)
  d : ℕ
  A₀ : ℕ
  denom : ∀ i,(word (letters i) c k).prod=d
  numer : ∀ i,A s (word (letters i) c k)=A₀
  reduced : d.Coprime A₀
  diff : Function.Injective (fun i => word (letters i) c k)
  x : index → ℕ
  y : index → ℕ
  trace : ∀ i,Trace s (word (letters i) c k) (x i) (y i)

attribute [instance] Window.finite

variable {S : Finset ℕ} {b c : ℕ} {δ η : ℝ} (w : Window S s T b c k δ)

def Window.full (i : w.index) := B s (word (w.letters i) c k)
def Window.suffix (i : w.index) (t : Fin k) := B s (word (w.letters i) (c+t) (k-t))

theorem Window.distinct : Function.Injective w.full := by
  apply B_injective w.trace w.diff
  · intro i
    rw [w.denom,w.numer]
    exact w.reduced
  · intro i j
    rw [w.denom,w.denom]
  intro i j
  rw [w.numer,w.numer]

theorem Window.recent (r : c+k=b+1) (i : w.index) (p : ℕ) (hp : p∈S)
    (j : ℕ) (u : c<j) (v : j≤b) (g : (w.Y i p).move j (b+1) 0=0) :
    ∃ t,p∣w.suffix i t := by
  refine ⟨⟨j-c,by omega⟩,?_⟩
  apply Walk.bias_dvd (w.affine i p hp)
  change (w.Y i p).move (c+(j-c)) (c+(j-c)+(k-(j-c))) 0=0
  rw [show c+(j-c)+(k-(j-c))=b+1 by omega,show c+(j-c)=j by omega]
  exact g

theorem Window.bounds_suffix (r : c+k=b+1) (i : w.index) (t : Fin k) :
    0<w.suffix i t ∧ w.suffix i t≤(T*(T+1))^k :=
  bias_bounds (w.bounds i) (by omega) (by omega) (by omega) (by omega)

def Window.toClass (r : c+k=b+1) (h : 0<k) (e : 0≤η) : Class S ((T*(T+1))^k) k δ η :=
  Walk.file S w.index _ k δ η w.past w.Y b c w.A₀ w.d (by omega) w.full w.suffix w.m
    w.history (by
      intro i p hp z
      have f := Walk.action (w.affine i p hp) c k z
      rw [r,w.denom,w.numer] at f
      exact f)
    (w.recent r)
    (fun i => (bias_bounds (w.bounds i) le_rfl r.le h le_rfl).2)
    w.distinct w.nn w.small w.atom
    (fun i t => (w.bounds_suffix r i t).1)
    (fun i t => (w.bounds_suffix r i t).2) e

open Real (log)
variable {J I : Type} [Fintype J] [Fintype I] {ρ : J → ℝ} {m : I → ℝ}
    {Y : I → ∀ p,Walk p} {P : ℕ} {n₀ : ℕ → ℕ} {ε ε₀ : ℝ}
    {K : J → Window S s T b c k δ}

/-- An upper comparison by conditional distributions, up to an exceptional mass. -/
def Covered (m : I → ℝ) (Y : I → ∀ p,Walk p) (ρ : J → ℝ)
    (K : J → Window S s T b c k δ) (ε₀ : ℝ) :=
  ∀ E : (∀ p,Walk p) → Prop,
    prob m (fun i => E (Y i)) ≤ ε₀+∑ j,ρ j*prob (K j).m (fun z => E ((K j).Y z))

lemma Covered.bound (a : Covered m Y ρ K ε₀) (f : ∀ p∈S,p.Prime)
    (r : c+k=b+1) (h : 0<k) (e : 0≤η) :
    (∑ i,m i*weight S (fun p => (Y i p).event (η*p) b)) ≤
      ε₀*mass S + ∑ j,ρ j*((K j).toClass r h e).cost := by
  rw [←prob_weight]
  calc
    _ ≤ ∑ p∈S,log p/p*(ε₀+∑ j,ρ j*prob (K j).m
        (fun z => ((K j).Y z p).event (η*p) b)) := by
      apply sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left (a (fun Z => (Z p).event (η*p) b))
        (div_nonneg (f p hp).log_pos.le (Nat.cast_nonneg _))
    _ = _ := by
      simp only [mul_add,mul_sum,sum_add_distrib,←sum_mul]
      rw [mul_comm _ (mass S),sum_comm]
      congr 1
      apply sum_congr rfl
      intro j _
      change _ = ρ j * (∑ z,(K j).m z*weight S (fun p => ((K j).Y z p).event (η*p) b))
      rw [←prob_weight,mul_sum]
      apply sum_congr rfl
      intro p _
      ring

/-- Weighted lower bound on the sizes of the forbidden residue sets.
Stationarity only needs to hold for the finitely many indicated shifts. -/
theorem forbidden (f : ∀ p∈S,p.Prime) (p₀ : 0<P) (q : ∀ p∈S,P≤p)
    (t : 0<T) (v : 0≤δ) (e : 0≤η)
    (w₀ : ∀ i,0 ≤ m i) (a : ∑ i,m i=1)
    (n₁ : ∀ p∈S,0<n₀ p) (n₂ : ∀ p∈S,η*p≤(n₀ p:ℝ)*ε)
    (st : Stationary S m Y η b n₀) (r : c+k=b+1) (h : 0<k)
    (p₁ : ∀ j,0 ≤ ρ j) (p₂ : ∑ j,ρ j≤1) (cv : Covered m Y ρ K ε₀) :
    (1-ε-ε₀)*mass S - quota S P ((T*(T+1))^k) k δ η ≤
      ∑ p∈S,log p/p*prob m (fun i => η*p<((Y i p).number 0 (n₀ p):ℝ)) :=
  weighted_roots f p₀ q (by positivity) v e w₀ a n₁ n₂ (fun i p _ => (Y i p).increases 0)
    (stationary_settled w₀ st) (fun j => (K j).toClass r h e) p₁ p₂ (cv.bound f r h e)

#print axioms word
#print axioms word_mem
#print axioms Walk.affine
#print axioms Walk.action
#print axioms Walk.bias_dvd
#print axioms bias_bounds
#print axioms Window.distinct
#print axioms Window.recent
#print axioms Window.bounds_suffix
#print axioms Window.toClass
#print axioms Covered.bound
#print axioms forbidden

end
end SigmaObsidianSieve

/-!
An elementary growth estimate for almost periods in a prime cyclic group.
Only Cauchy-Davenport is needed.
-/
namespace SigmaObsidianShrink
noncomputable section
open Finset SigmaObsidianSieve
open scoped Classical Pointwise

variable {p m n : ℕ} [NeZero p] {b : ℝ} {d : ZMod p → ℝ}

def ball (d : ZMod p → ℝ) (b : ℝ) (n : ℕ) :=
  univ.filter fun z => d z ≤ n*b

lemma zero_mem (h : d 0=0) (z : 0≤b) (n : ℕ) : (ball d b n).Nonempty :=
  ⟨0,mem_filter.mpr ⟨mem_univ _,h.le.trans (mul_nonneg (Nat.cast_nonneg _) z)⟩⟩

lemma add_ball (s : ∀ x y,d (x+y) ≤ d x+d y) (b : ℝ) (m n : ℕ) :
    ball d b m + ball d b n ⊆ ball d b (m+n) := by
  intro x e
  obtain ⟨u,a,v,c,rfl⟩ := mem_add.mp e
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [Nat.cast_add,add_mul]
  exact (s u v).trans (add_le_add (mem_filter.mp a).2 (mem_filter.mp c).2)

theorem growth (f : p.Prime) (h : d 0=0) (z : 0≤b)
    (s : ∀ x y,d (x+y) ≤ d x+d y) (n : ℕ) :
    min p (1 + n*((ball d b 1).card-1)) ≤ (ball d b n).card := by
  have a := card_pos.mpr (zero_mem h z 1)
  induction n with
  | zero =>
    rw [zero_mul,add_zero]
    exact (min_le_right _ _).trans (card_pos.mpr (zero_mem h z 0))
  | succ n ih =>
    refine le_trans ?_ ((ZMod.cauchy_davenport f (zero_mem h z n) (zero_mem h z 1)).trans
      (card_le_card (add_ball s b n 1)))
    rw [Nat.succ_mul]
    omega

theorem short_ball (f : p.Prime) (h : d 0=0) (z : 0≤b)
    (s : ∀ x y,d (x+y) ≤ d x+d y) (l : (m:ℝ)*b*p < ∑ x,d x) :
    m*(ball d b 1).card < p+m := by
  have q : (ball d b m).card<p := by
    by_contra! t
    have a : ball d b m=univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_univ,ZMod.card]; exact t)
    have u : ∀ x ∈ (univ : Finset (ZMod p)), d x ≤ (m:ℝ)*b :=
      fun x hx => (mem_filter.mp (show x∈ball d b m by rw [a]; exact hx)).2
    have w := sum_le_sum u
    rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_comm] at w
    exact l.not_ge w
  have r := growth f h z s m
  have a := card_pos.mpr (zero_mem h z 1)
  have e : m*(ball d b 1).card=m*((ball d b 1).card-1)+m := by
    rw [←Nat.mul_succ]
    exact congrArg (fun j => m*j) (by omega)
  omega

variable {A : Finset (ZMod p)} {η : ℝ}

/-- Number of members of A lost after a shift. -/
def gap (A : Finset (ZMod p)) (v : ZMod p) : ℝ :=
  ∑ i,mark (i∈A ∧ i+v∉A)

lemma gap_nn (A : Finset (ZMod p)) (v : ZMod p) : 0 ≤ gap A v :=
  sum_nonneg fun _ _ => mark_nn _

lemma gap_zero (A : Finset (ZMod p)) : gap A 0=0 := by
  simp [gap,mark]

lemma gap_add (A : Finset (ZMod p)) (u v : ZMod p) :
    gap A (u+v) ≤ gap A u + gap A v := by
  have e : gap A v = ∑ i,mark (i+u∈A ∧ i+u+v∉A) := by
    symm
    exact Fintype.sum_equiv (Equiv.addRight u) _ _ (fun _ => rfl)
  rw [e]
  unfold gap
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [←add_assoc]
  unfold mark
  split_ifs <;> grind

lemma sum_mark (A : Finset (ZMod p)) : (∑ i,mark (i∈A))=(A.card:ℝ) := by
  rw [←sum_subset (subset_univ A) (fun i _ h => mark_neg h)]
  rw [sum_congr rfl (fun i (h : i∈A) => mark_pos h)]
  simp

lemma gap_sum (A : Finset (ZMod p)) :
    ∑ v,gap A v=(A.card:ℝ)*(p-A.card:ℝ) := by
  have e (i : ZMod p) : ∑ v,mark (i∈A ∧ i+v∉A)=mark (i∈A)*(p-A.card:ℝ) := by
    by_cases g : i∈A
    · rw [mark_pos g,one_mul]
      have a : ∑ v,mark (i+v∈A)=(A.card:ℝ) := by
        rw [←sum_mark]
        exact Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)
      have k (v) : mark (i∈A ∧ i+v∉A)=1-mark (i+v∈A) := by
        by_cases t : i+v∈A <;> simp [mark,g,t]
      simp only [k,sum_sub_distrib,a,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
    simp [g,mark]
  unfold gap
  rw [sum_comm]
  simp only [e,←sum_mul,sum_mark]

/-- The allowed input residues compatible with both sampled translations. -/
def meet (A : Finset (ZMod p)) (f : Equiv.Perm (ZMod p)) (u v : ZMod p) :=
  univ.filter fun i => f i+u∈A ∧ f i+v∈A

lemma gap_meet (A : Finset (ZMod p)) (f : Equiv.Perm (ZMod p)) (u v : ZMod p) :
    ((meet A f u v).card:ℝ)+gap A (v-u)=A.card := by
  have a : gap A (v-u)=∑ i,mark (f i+u∈A ∧ f i+v∉A) := by
    symm
    apply Fintype.sum_equiv (f.trans (Equiv.addRight u))
    intro i
    simp [show f i+u+(v-u)=f i+v by abel]
  have b : ∑ i,mark (f i+u∈A)=(A.card:ℝ) := by
    rw [←sum_mark]
    exact Fintype.sum_equiv (f.trans (Equiv.addRight u)) _ _ (fun _ => rfl)
  rw [a,←sum_mark,←b,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [meet,mem_filter,mem_univ,true_and]
  unfold mark
  split_ifs <;> grind

variable {τ : ℝ}

lemma scarce (f : p.Prime) (q : m ≤ p) (h : 2≤η*m)
    (z : 0≤τ) (t : (m:ℝ)*τ<η^2)
    (l : η*p≤(A.card:ℝ)) (u : (A.card:ℝ)+η*p≤p) :
    ((ball (gap A) (τ*p) 1).card : ℝ) ≤ η*p := by
  have np : (0:ℝ)<p := by exact_mod_cast f.pos
  have nm : (0:ℝ) < m := by
    by_contra! r
    have g := le_antisymm r (Nat.cast_nonneg _)
    rw [g,mul_zero] at h
    norm_num at h
  have ne : 0<η := pos_of_mul_pos_left (by linarith : 0<η*m) nm.le
  have r : (m:ℝ)*(τ*p)*p < ∑ x,gap A x := by
    rw [gap_sum]
    calc
      _ < η*p*(η*p) := by
        have a := mul_lt_mul_of_pos_right t (sq_pos_of_pos np)
        linarith only [a]
      _ ≤ _ := mul_le_mul l (by linarith only [u]) (by positivity) (Nat.cast_nonneg _)
  have a : (m:ℝ)*(ball (gap A) (τ*p) 1).card < p + (m:ℝ) := by
    exact_mod_cast short_ball f (gap_zero A) (by positivity) (gap_add A) r
  have q' : (m:ℝ)≤p := by exact_mod_cast q
  apply le_of_mul_le_mul_left _ nm
  linarith only [a,q',mul_le_mul_of_nonneg_right h np.le]

omit [NeZero p] in
lemma pull {F : Finset (ZMod p)} (g : Equiv.Perm (ZMod p)) :
    ∃ G : Finset ℕ,G.card≤F.card ∧ ∀ B : ℕ,g (B:ZMod p)∈F → B%p∈G := by
  refine ⟨F.image (fun z => (g.symm z).val),card_image_le,?_⟩
  intro B b
  exact mem_image.mpr ⟨_,b,by rw [Equiv.symm_apply_apply,ZMod.val_natCast]⟩

/-- For each fixed input and one reference shift, only a short list of second
shifts fails to reduce the set of allowed inputs by a fixed fraction. -/
theorem reduce (f : p.Prime) (q : m ≤ p) (h : 2≤η*m)
    (z : 0≤τ) (t : (m:ℝ)*τ<η^2) (a : (A.card:ℝ)+η*p≤p)
    (r g : Equiv.Perm (ZMod p)) (x u : ZMod p) :
    ∃ F : Finset ℕ,(F.card:ℝ)≤η*p ∧ ∀ B : ℕ,r x+g (B:ZMod p)∈A →
      ((meet A r u (g (B:ZMod p))).card:ℝ)+τ*p ≤ A.card ∨ B%p∈F := by
  rcases le_total (A.card:ℝ) (η*p) with l|l
  · obtain ⟨F,y,v⟩ := pull (F := A) (g.trans (Equiv.addLeft (r x)))
    exact ⟨F,(Nat.cast_le.mpr y).trans l,fun B k => Or.inr (v B k)⟩
  obtain ⟨F,y,v⟩ := pull (F := ball (gap A) (τ*p) 1) (g.trans (Equiv.subRight u))
  refine ⟨F,(Nat.cast_le.mpr y).trans (scarce f q h z t l a),?_⟩
  intro B _
  rcases le_total (τ*p) (gap A (g (B:ZMod p)-u)) with d|d
  · exact Or.inl ((add_le_add le_rfl d).trans_eq (gap_meet _ _ _ _))
  refine Or.inr (v B (mem_filter.mpr ⟨mem_univ _,?_⟩))
  rw [Nat.cast_one,one_mul]
  exact d

#print axioms ball
#print axioms growth
#print axioms short_ball
#print axioms gap
#print axioms gap_add
#print axioms gap_sum
#print axioms gap_meet
#print axioms scarce
#print axioms pull
#print axioms reduce

end
end SigmaObsidianShrink

/-!
A fixed reference translation and all but a short list of alternative
translations force a uniform decrease of the weighted size of a box.
-/
namespace SigmaObsidianShrink
noncomputable section
open Finset SigmaObsidianSieve
open Real (log)
open scoped Classical

abbrev Box := ∀ p : ℕ, Finset (ZMod p)
abbrev State := ∀ p : ℕ, ZMod p

def inside (S : Finset ℕ) (A : Box) (x : State) := ∀ p∈S,x p∈A p
def width (S : Finset ℕ) (A : Box) :=
  ∑ p∈S,log p/p * ((A p).card/(p:ℝ))
def narrow (S : Finset ℕ) (η : ℝ) (A : Box) :=
  ∀ p∈S,((A p).card:ℝ)+η*p≤p

structure Channel where
  f : ∀ p,Equiv.Perm (ZMod p)
  g : ∀ p,Equiv.Perm (ZMod p)

def Channel.act (W : Channel) (B : ℕ) (x : State) : State :=
  fun p => W.f p (x p) + W.g p (B:ZMod p)

def Channel.both (W : Channel) (A : Box) (a b : ℕ) : Box :=
  fun p => if hp : p≠0 then
    let _ : NeZero p := ⟨hp⟩
    meet (A p) (W.f p) (W.g p (a:ZMod p)) (W.g p (b:ZMod p))
  else ∅

variable {S : Finset ℕ} {H m p a b : ℕ} {ε η τ δ : ℝ} {A : Box}
variable {W : Channel} {x : State}

lemma Channel.both_apply (W : Channel) (A : Box) (a b p : ℕ) [NeZero p] :
    W.both A a b p=meet (A p) (W.f p) (W.g p (a:ZMod p)) (W.g p (b:ZMod p)) := by
  simp only [both,SigmaObsidianPin.dependent (NeZero.ne p)]

lemma both_mem (f : ∀ p∈S,p.Prime) (u : inside S A (W.act a x)) (v : inside S A (W.act b x)) :
    inside S (W.both A a b) x := by
  intro p hp
  let _ : NeZero p := ⟨(f p hp).ne_zero⟩
  rw [Channel.both_apply]
  exact mem_filter.mpr ⟨mem_univ _,u p hp,v p hp⟩

lemma both_card (f : p.Prime) (W : Channel) (A : Box) (a b : ℕ) :
    ((W.both A a b p).card:ℝ) ≤ (A p).card := by
  let _ : NeZero p := ⟨f.ne_zero⟩
  rw [Channel.both_apply]
  exact le_trans (le_add_of_nonneg_right (gap_nn _ _)) (gap_meet ..).le

lemma both_narrow (f : ∀ p∈S,p.Prime) (h : narrow S η A) (W : Channel) (a b : ℕ) :
    narrow S η (W.both A a b) := fun p hp =>
  (add_le_add (both_card (f p hp) W A a b) le_rfl).trans (h p hp)

lemma width_nn (f : ∀ p∈S,p.Prime) (A : Box) : 0≤width S A :=
  sum_nonneg fun p hp => mul_nonneg (div_nonneg (f p hp).log_pos.le (Nat.cast_nonneg _))
    (by positivity)

lemma width_le (f : ∀ p∈S,p.Prime) (A : Box) : width S A ≤ mass S := by
  apply sum_le_sum
  intro p hp
  let _ : NeZero p := ⟨(f p hp).ne_zero⟩
  have a : (A p).card ≤ p := by simpa only [card_univ,ZMod.card] using card_le_univ (A p)
  have n : (0:ℝ)<p := by exact_mod_cast (f p hp).pos
  exact mul_le_of_le_one_right (div_nonneg (f p hp).log_pos.le n.le)
    ((div_le_one n).mpr (by exact_mod_cast a))

def Good (S : Finset ℕ) (W : Channel) (A : Box) (τ : ℝ) (a b : ℕ) :=
  width S (W.both A a b) + τ*(mass S/2) ≤ width S A

structure Scale (S : Finset ℕ) (H m : ℕ) (η τ δ : ℝ) : Prop where
  prime : ∀ p∈S,p.Prime
  large : ∀ p∈S,m ≤ p
  loss : 2 ≤ η*m
  pos : 0<η
  gain : 0<τ
  margin : (m:ℝ)*τ<η^2
  size : 0<H
  atom : 0<δ
  log : mass S*(η*(Real.log H+δ*theta S)) < (mass S/2)^2

variable (g : Scale S H m η τ δ)

lemma Scale.lists (g : Scale S H m η τ δ) (h : narrow S η A) (W : Channel)
    (a : ℕ) (x : State) :
    ∃ F : ℕ → Finset ℕ, (∀ p∈S,((F p).card:ℝ)≤η*p) ∧
    ∀ b : ℕ,inside S A (W.act b x) →
      width S (W.both A a b) + τ*mass S ≤
        width S A + τ*weight S (fun p => b%p∈F p) := by
  have l (p : ℕ) (hp : p∈S) : ∃ F : Finset ℕ,(F.card:ℝ)≤η*p ∧
      ∀ b : ℕ,W.act b x p∈A p →
      ((W.both A a b p).card:ℝ)+τ*p ≤ (A p).card ∨ b%p∈F := by
    let _ : NeZero p := ⟨(g.prime p hp).ne_zero⟩
    simp only [Channel.both_apply]
    exact reduce (g.prime p hp) (g.large p hp) g.loss g.gain.le g.margin (h p hp)
      (W.f p) (W.g p) (x p) (W.g p (a:ZMod p))
  choose! F f r using l
  refine ⟨F,f,?_⟩
  intro b z
  unfold width mass weight
  rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have n : (0:ℝ)<p := by exact_mod_cast (g.prime p hp).pos
  have v : 0≤Real.log p/p := div_nonneg (g.prime p hp).log_pos.le n.le
  by_cases k : b%p∈F p
  · rw [SigmaObsidianPin.chosen k]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (both_card (g.prime p hp) W A a b) n.le) v) le_rfl
  rw [SigmaObsidianPin.rejected k,mul_zero,add_zero,mul_comm τ,←mul_add]
  apply mul_le_mul_of_nonneg_left _ v
  rw [div_add' _ _ _ n.ne',div_le_div_iff_of_pos_right n]
  exact (r p hp b (z p hp)).resolve_right k

lemma Scale.heavy (g : Scale S H m η τ δ) (h : narrow S η A) (W : Channel)
    (a : ℕ) (x : State) :
    ∃ F : ℕ → Finset ℕ, (∀ p∈S,((F p).card:ℝ)≤η*p) ∧
    ∀ b : ℕ,inside S A (W.act b x) → ¬Good S W A τ a b →
      mass S/2 ≤ weight S (fun p => b%p∈F p) := by
  obtain ⟨F,f,r⟩ := g.lists h W a x
  refine ⟨F,f,?_⟩
  intro b y v
  unfold Good at v
  apply le_of_mul_le_mul_left _ g.gain
  linarith only [r b y,v]

variable {I : Type} [Fintype I] {B : I → ℕ}

def rejected (S : Finset ℕ) (W : Channel) (A : Box) (τ : ℝ)
    (B : I → ℕ) (x : State) (a : ℕ) :=
  univ.filter fun j => inside S A (W.act (B j) x) ∧ ¬Good S W A τ a (B j)

theorem Scale.rejected_card (g : Scale S H m η τ δ) (h : narrow S η A)
    (d : ∀ i,B i≤H) (y : Function.Injective B)
    (W : Channel) (x : State) (a : ℕ) :
    ((rejected S W A τ B x a).card:ℝ) ≤ 1/δ := by
  by_contra! r
  let T := rejected S W A τ B x a
  have t : (0:ℝ)<T.card := lt_trans (one_div_pos.mpr g.atom) r
  let u : T → ℝ := fun _ => 1/T.card
  let C : T → ℕ := fun i => B i.val
  have e : ∑ i,u i=1 := by
    simp only [u,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    field_simp
  have j : ∀ i,u i≤δ := fun _ => (one_div_lt g.atom t |>.mp r).le
  obtain ⟨F,f,l⟩ := g.heavy h W a x
  have q := average_hit (m:=u) (B:=C) g.prime g.size (fun i => d i.val)
    (y.comp Subtype.val_injective) (fun _ => (one_div_pos.mpr t).le) e.le g.atom.le j g.pos.le f
  have z : mass S/2 ≤ ∑ p∈S,Real.log p/p*hit u C p (F p) := by
    rw [←weighted_hit]
    conv => lhs; rw [←one_mul (mass S/2),←e,sum_mul]
    apply sum_le_sum
    intro i _
    obtain ⟨v,w⟩ := (mem_filter.mp i.property).2
    exact mul_le_mul_of_nonneg_left (l _ v w) (one_div_pos.mpr t).le
  exact g.log.not_ge ((pow_le_pow_left₀ (div_nonneg (mass_nn g.prime) (by norm_num)) z 2).trans q)

#print axioms Channel.act
#print axioms Channel.both
#print axioms both_mem
#print axioms both_card
#print axioms width_nn
#print axioms width_le
#print axioms Scale
#print axioms Scale.lists
#print axioms Scale.heavy
#print axioms Scale.rejected_card

end
end SigmaObsidianShrink

/-!
A double counting argument replaces two independent resamplings of a
short affine word. It needs only a bound on each conditional atom.
-/
namespace SigmaObsidianShrink
noncomputable section
open Finset SigmaObsidianSieve
open scoped Classical

variable {I Ω : Type} [Fintype I] [Fintype Ω] {B : I → ℕ} {S : Finset ℕ}
variable {H m : ℕ} {η τ δ a K : ℝ} {A : Box}
variable {W : Channel} {x : State}
variable {X Y : Ω → State} {μ : Ω → ℝ}

def accepts (S : Finset ℕ) (W : Channel) (A : Box) (B : I → ℕ) (x : State) : ℝ :=
  ∑ i,mark (inside S A (W.act (B i) x))

def pair (S : Finset ℕ) (W : Channel) (A : Box) (τ : ℝ) (u v : ℕ) (x : State) :=
  Good S W A τ u v ∧ inside S (W.both A u v) x

lemma pair_cost (f : ∀ p∈S,p.Prime) (A : Box) (τ : ℝ) (W : Channel)
    (u v : ℕ) (x : State) :
    mark (inside S A (W.act u x))*mark (inside S A (W.act v x)) ≤
    mark (inside S A (W.act v x) ∧ ¬Good S W A τ u v) + mark (pair S W A τ u v x) := by
  by_cases l : inside S A (W.act u x) ∧ inside S A (W.act v x)
  · have q := both_mem f l.1 l.2
    by_cases z : Good S W A τ u v <;> simp [mark,pair,z,q,l.1,l.2]
  rw [show mark (inside S A (W.act u x))*mark (inside S A (W.act v x))=0 by
    unfold mark; split_ifs <;> grind]
  exact add_nonneg (mark_nn _) (mark_nn _)

lemma mark_filter (D : I → Prop) (C : Finset I) (e : ∀ i,i∈C ↔ D i) :
    (∑ i,mark (D i))=(C.card:ℝ) := by
  rw [←sum_subset (subset_univ C) (fun i _ h => mark_neg (mt (e i).mpr h))]
  rw [sum_congr rfl (fun i (h : i∈C) => mark_pos ((e i).mp h))]
  simp

theorem Scale.square (g : Scale S H m η τ δ) (h : narrow S η A)
    (d : ∀ i,B i≤H) (y : Function.Injective B)
    (W : Channel) (x : State) :
    (accepts S W A B x)^2 ≤ (Fintype.card I:ℝ)/δ+
      ∑ i,∑ j,mark (pair S W A τ (B i) (B j) x) := by
  have q (i : I) :
      (∑ j,mark (inside S A (W.act (B j) x) ∧ ¬Good S W A τ (B i) (B j)))≤1/δ := by
    rw [mark_filter _ (rejected S W A τ B x (B i)) (by simp [rejected])]
    exact g.rejected_card h d y W x (B i)
  calc
    _ = ∑ i,∑ j,mark (inside S A (W.act (B i) x))*mark (inside S A (W.act (B j) x)) := by
      simp only [accepts,sq,←mul_sum,←sum_mul]
    _ ≤ ∑ i,(1/δ + ∑ j,mark (pair S W A τ (B i) (B j) x)) := by
      apply sum_le_sum
      intro i _
      have t := sum_le_sum (s:=univ) (fun j _ => pair_cost g.prime A τ W (B i) (B j) x)
      rw [sum_add_distrib] at t
      exact t.trans (add_le_add (q i) le_rfl)
    _ = _ := by
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one_div]

def amount (S : Finset ℕ) (A : Box) (μ : Ω → ℝ) (X : Ω → State) :=
  prob μ (fun i => inside S A (X i))

def Arrow (S : Finset ℕ) (W : Channel) (B : I → ℕ) (a : ℝ)
    (μ : Ω → ℝ) (X Y : Ω → State) : Prop :=
  ∀ A : Box, amount S A μ Y ≤ a * ∑ i,μ i*accepts S W A B (X i)

lemma prob_false {D : Ω → Prop} (h : ∀ i,¬D i) (μ : Ω → ℝ) : prob μ D = 0 := by
  unfold prob
  exact sum_eq_zero fun i _ => by rw [mark_neg (h i),mul_zero]

lemma square_mean (w : ∀ i,0 ≤ μ i) (b : ∑ i,μ i=1) (f : Ω → ℝ) :
    (∑ i,μ i*f i)^2 ≤ ∑ i,μ i*(f i)^2 := by
  have s : (∑ i,μ i*f i)^2 ≤ (∑ i,μ i) * ∑ i,μ i*(f i)^2 := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun i _ => w i
    · exact fun i _ => mul_nonneg (w i) (sq_nonneg _)
    exact fun i _ => le_of_eq (by ring)
  rwa [b,one_mul] at s

lemma expect_pairs {D : I → I → Ω → Prop} (b : ∑ i,μ i=1)
    (z : ∀ i j,prob μ (D i j) ≤ K) (L : ℝ) :
    (∑ i,μ i*(L+∑ j,∑ k,mark (D j k i))) ≤ L+(Fintype.card I:ℝ)^2*K := by
  simp only [mul_add,sum_add_distrib,mul_sum]
  rw [←sum_mul,b,one_mul]
  apply add_le_add le_rfl
  calc
    _ = ∑ j,∑ k,prob μ (D j k) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      rfl
    _ ≤ ∑ _j : I,∑ _k : I,K :=
      sum_le_sum fun j _ => sum_le_sum fun k _ => z j k
    _ = _ := by simp [sq,mul_assoc]

theorem Scale.resample (g : Scale S H m η τ δ) (h : narrow S η A)
    (d : ∀ i,B i≤H) (y : Function.Injective B)
    (w : ∀ i,0 ≤ μ i) (b : ∑ i,μ i=1) (pa : 0≤a)
    (r : Arrow S W B a μ X Y)
    (pK : 0≤K) (z : ∀ C : Box,narrow S η C →
      width S C + τ*(mass S/2) ≤ width S A → amount S C μ X≤K) :
    amount S A μ Y ≤ a*Real.sqrt ((Fintype.card I:ℝ)/δ+(Fintype.card I:ℝ)^2*K) := by
  have t (i j : I) : prob μ (fun o => pair S W A τ (B i) (B j) (X o)) ≤ K := by
    by_cases u : Good S W A τ (B i) (B j)
    · exact (prob_le w (fun _ h => h.2)).trans (z _ (both_narrow g.prime h _ _ _) u)
    rw [prob_false (fun _ q => u q.1)]
    exact pK
  refine (r A).trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) pa)
  refine (square_mean w b _).trans ?_
  refine le_trans ?_ (expect_pairs b t ((Fintype.card I:ℝ)/δ))
  exact sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (g.square h d y W (X o)) (w o)

#print axioms Scale.square
#print axioms Arrow
#print axioms square_mean
#print axioms Scale.resample

end
end SigmaObsidianShrink

/-!
Alternating the two sampling directions. A large weight on a product of
proper residue sets forces one of the two conditional word laws to have
a large atom.
-/
namespace SigmaObsidianShrink
noncomputable section
open Finset SigmaObsidianSieve
open scoped Classical

variable {I Ω : Type} [Fintype I] [Fintype Ω] {B : I → ℕ} {S : Finset ℕ}
variable {H m n M : ℕ} {η τ δ a K : ℝ} {A : Box}
variable {W V : Channel} {X Y : Ω → State} {μ : Ω → ℝ}

/-- Bound after n repetitions. The square root comes from the two draws. -/
def bound (M : ℕ) (a δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => a*Real.sqrt ((M:ℝ)/δ+(M:ℝ)^2*bound M a δ n)

theorem bound_nn (j : 0≤a) (δ : ℝ) (M n : ℕ) : 0≤bound M a δ n := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [bound]; exact mul_nonneg j (Real.sqrt_nonneg _)

lemma Scale.mass_pos (g : Scale S H m η τ δ) : 0 < mass S := by
  rcases (mass_nn g.prime).eq_or_lt with z|p
  · have l := g.log
    rw [←z,zero_mul,zero_div,zero_pow (by decide : 2≠0)] at l
    exact False.elim (lt_irrefl _ l)
  exact p

theorem Scale.iterate (g : Scale S H m η τ δ)
    (d : ∀ i,B i≤H) (y : Function.Injective B)
    (w : ∀ i,0 ≤ μ i) (b : ∑ i,μ i=1) (pa : 0≤a)
    (f : Arrow S W B a μ X Y) (r : Arrow S V B a μ Y X)
    (h : narrow S η A) (t : width S A < n*(τ*(mass S/2))) :
    amount S A μ Y ≤ bound (Fintype.card I) a δ n := by
  induction n generalizing X Y W V A with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at t
    exact False.elim (t.not_ge (width_nn g.prime A))
  | succ n ih =>
    rw [bound]
    refine g.resample h d y w b pa f (bound_nn pa δ _ _) ?_
    intro C c v
    apply ih r f c
    rw [Nat.cast_succ,add_mul,one_mul] at t
    exact lt_of_add_lt_add_right (v.trans_lt t)

theorem Scale.exclusion (g : Scale S H m η τ δ)
    (d : ∀ i,B i≤H) (y : Function.Injective B)
    (w : ∀ i,0 ≤ μ i) (b : ∑ i,μ i=1) (pa : 0≤a)
    (f : Arrow S W B a μ X Y) (r : Arrow S V B a μ Y X)
    (h : narrow S η A) (t : 2<(n:ℝ)*τ) :
    amount S A μ Y ≤ bound (Fintype.card I) a δ n := by
  refine g.iterate d y w b pa f r h (lt_of_le_of_lt (width_le g.prime A) ?_)
  linarith only [mul_lt_mul_of_pos_right t g.mass_pos]

def Atoms (μ : Ω → ℝ) (X : Ω → State) (D : Ω → I) (a : ℝ) :=
  ∀ x i,prob μ (fun o => X o=x ∧ D o=i)≤a*prob μ (fun o => X o=x)

lemma split_prob {J : Type} (f : Ω → J) (C : Ω → Prop) (μ : Ω → ℝ)
    {T : Finset J} (h : ∀ i,f i∈T) :
    prob μ C = ∑ j∈T,prob μ (fun o => f o=j ∧ C o) := by
  unfold prob
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (f i)]
  · simp only [true_and]
  · exact fun y _ ne => by rw [mark_neg (fun t => ne t.1.symm),mul_zero]
  exact fun e => False.elim (e (h i))

omit [Fintype I] in
lemma Atoms.test {D : Ω → I} (v : Atoms μ X D a) (i : I) (C : State → Prop) :
    prob μ (fun o => D o=i ∧ C (X o)) ≤ a*prob μ (fun o => C (X o)) := by
  have f (o : Ω) : X o ∈ univ.image X := mem_image.mpr ⟨o,mem_univ _,rfl⟩
  rw [split_prob X _ _ f,split_prob X (fun o => C (X o)) _ f,mul_sum]
  apply sum_le_sum
  intro x _
  by_cases t : C x
  · have q : (fun o => X o=x ∧ D o=i ∧ C (X o))=(fun o => X o=x ∧ D o=i) := by
      ext; grind
    have r : (fun o => X o=x ∧ C (X o))=(fun o => X o=x) := by ext; grind
    rw [q,r]
    exact v x i
  rw [prob_false (D:=fun o => X o=x ∧ D o=i ∧ C (X o)) (fun _ h => t (h.1 ▸ h.2.2)),
    prob_false (D:=fun o => X o=x ∧ C (X o)) (fun _ h => t (h.1 ▸ h.2)),mul_zero]

lemma Atoms.arrow {D : Ω → I} (v : Atoms μ X D a)
    (e : ∀ o,∀ p∈S,Y o p=W.act (B (D o)) (X o) p) : Arrow S W B a μ X Y := by
  intro C
  unfold amount
  rw [split_prob D _ _ (fun _ => mem_univ _)]
  calc
    _ ≤ ∑ i,a*prob μ (fun o => inside S C (W.act (B i) (X o))) := by
      apply sum_le_sum
      intro i _
      have q : (fun o => D o=i ∧ inside S C (Y o)) =
          (fun o => D o=i ∧ inside S C (W.act (B i) (X o))) := by
        ext o
        by_cases t : D o=i
        · subst i
          simp only [true_and]
          exact forall_congr' fun p => forall_congr' fun hp => by rw [e o p hp]
        simp [t]
      rw [q]
      exact v.test i (fun x => inside S C (W.act (B i) x))
    _ = _ := by
      rw [←mul_sum]
      unfold prob accepts
      rw [sum_comm]
      simp only [mul_sum]

/-- Pointwise finite formulation in terms of two conditional mass bounds.
The probability of the narrow box can be any number in [0,1]. -/
theorem Scale.barrier {D : Ω → I} (g : Scale S H m η τ δ)
    (d : ∀ i,B i≤H) (y : Function.Injective B)
    (w : ∀ i,0 ≤ μ i) (b : ∑ i,μ i=1) (pa : 0≤a)
    (f : Atoms μ X D a) (r : Atoms μ Y D a)
    (e : ∀ o,∀ p∈S,Y o p=W.act (B (D o)) (X o) p)
    (l : ∀ o,∀ p∈S,X o p=V.act (B (D o)) (Y o) p)
    (h : narrow S η A) (t : 2<(n:ℝ)*τ) :
    amount S A μ Y ≤ bound (Fintype.card I) a δ n :=
  g.exclusion d y w b pa (f.arrow e) (r.arrow l) h t

#print axioms bound
#print axioms Scale.mass_pos
#print axioms Scale.iterate
#print axioms Scale.exclusion
#print axioms Atoms
#print axioms split_prob
#print axioms Atoms.test
#print axioms Atoms.arrow
#print axioms Scale.barrier

end
end SigmaObsidianShrink

/-!
Remove exceptional edges of a joint distribution, preserving both
conditional word bounds after normalization.
-/
namespace SigmaObsidianShrink
noncomputable section
open Finset SigmaObsidianSieve
open scoped Classical

variable {I Ω : Type} [Fintype Ω] {D : Ω → I} {a c : ℝ}
variable {X Y : Ω → State} {μ : Ω → ℝ} {G T : Finset Ω}

def cost (μ : Ω → ℝ) (X : Ω → State) (T : Finset Ω) :=
  prob μ (fun o => X o ∈ T.image X)

def profit (μ : Ω → ℝ) (X Y : Ω → State) (c : ℝ) (T : Finset Ω) :=
  prob μ (·∈T) - c*(cost μ X T + cost μ Y T)

def restrict (μ : Ω → ℝ) (T : Finset Ω) (o : Ω) := μ o*mark (o∈T)

def renorm (μ : Ω → ℝ) (T : Finset Ω) (o : Ω) :=
  restrict μ T o / prob μ (·∈T)

def Regular (μ : Ω → ℝ) (X : Ω → State) (T : Finset Ω) (c : ℝ) : Prop :=
  ∀ x∈T.image X,c * prob μ (fun o => X o=x) ≤ prob (restrict μ T) (fun o => X o=x)

def Light (μ : Ω → ℝ) (X : Ω → State) (D : Ω → I) (G : Finset Ω) (a : ℝ) :=
  ∀ x i,prob (restrict μ G) (fun o => X o=x ∧ D o=i)≤a*prob μ (fun o => X o=x)

lemma prob_nn (w : ∀ i,0 ≤ μ i) (C : Ω → Prop) : 0 ≤ prob μ C :=
  sum_nonneg fun i _ => mul_nonneg (w i) (mark_nn _)

lemma prob_one (w : ∀ i,0 ≤ μ i) (b : ∑ i,μ i=1) (C : Ω → Prop) :
    prob μ C ≤ 1 := by
  rw [←b]
  apply sum_le_sum
  intro i _
  apply mul_le_of_le_one_right (w i)
  unfold mark
  split <;> simp

lemma restricted (μ : Ω → ℝ) (T : Finset Ω) (C : Ω → Prop) :
    prob (restrict μ T) C=prob μ (fun o => o∈T ∧ C o) := by
  unfold prob
  apply sum_congr rfl
  intro i _
  by_cases k : i∈T <;> simp [restrict,mark,k]

lemma normalized (μ : Ω → ℝ) (T : Finset Ω) (C : Ω → Prop) :
    prob (renorm μ T) C=prob (restrict μ T) C / prob μ (·∈T) := by
  unfold prob renorm
  rw [sum_div]
  exact sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _

lemma split (T : Finset Ω) (μ : Ω → ℝ) (X : Ω → State) (x : State) :
    prob μ (·∈T) = prob μ (·∈T.filter (fun o => X o≠x)) +
      prob (restrict μ T) (fun o => X o=x) := by
  rw [restricted]
  unfold prob
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [mem_filter]
  by_cases g : i∈T <;> by_cases h : X i=x <;> simp [mark,g,h]

theorem regular (w : ∀ i,0 ≤ μ i) (l : 0<c)
    (e : ∀ R ⊆ T,profit μ X Y c R ≤ profit μ X Y c T) :
    Regular μ X T c := by
  intro x h
  let R := T.filter (fun o => X o ≠ x)
  have a : R ⊆ T := filter_subset _ _
  have j : cost μ Y R ≤ cost μ Y T :=
    prob_le w fun _ k => image_subset_image a k
  have k : cost μ X R + prob μ (fun o => X o=x) ≤ cost μ X T := by
    unfold cost prob
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases v : X i=x
    · have m : X i∉R.image X := by
        intro y
        obtain ⟨z,n,u⟩ := mem_image.mp y
        exact (mem_filter.mp n).2 (u.trans v)
      have t : X i∈T.image X := v.symm ▸ h
      rw [mark_neg m,mark_pos t,mark_pos v,mul_zero,zero_add]
    rw [mark_neg v,mul_zero,add_zero]
    apply mul_le_mul_of_nonneg_left _ (w i)
    by_cases p : X i∈R.image X
    · rw [mark_pos p,mark_pos (image_subset_image a p)]
    rw [mark_neg p]
    exact mark_nn _
  have y := e R a
  unfold profit at y
  have b := split T μ X x
  change prob μ (·∈T) = prob μ (·∈R) + prob (restrict μ T) (fun o => X o=x) at b
  linarith only [y,b,mul_le_mul_of_nonneg_left j l.le,mul_le_mul_of_nonneg_left k l.le]

theorem Light.atoms (h : Light μ X D G a) (w : ∀ i,0 ≤ μ i) (l : 0<c)
    (u : 0≤a) (t : T ⊆ G) (p : 0<prob μ (·∈T)) (e : Regular μ X T c) :
    Atoms (renorm μ T) X D (a/c) := by
  intro x i
  rw [normalized,normalized,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ p.le
  by_cases q : x∈T.image X
  · have y := h x i
    rw [restricted] at y
    rw [restricted]
    refine le_trans ((prob_le w (fun o k => And.intro (t k.1) k.2)).trans y) ?_
    have k := mul_le_mul_of_nonneg_left (e x q) u
    rw [div_mul_eq_mul_div,le_div_iff₀ l]
    linarith only [k]
  rw [restricted,restricted]
  have r : ∀ o,¬ (o∈T ∧ X o=x) := fun o k => q (mem_image.mpr ⟨o,k.1,k.2⟩)
  have s : ∀ o,¬ (o∈T ∧ X o=x ∧ D o=i) := fun o k => r o ⟨k.1,k.2.1⟩
  rw [prob_false s,prob_false r,mul_zero]

/-- Retain a positive mass on which both conditional bounds hold. -/
theorem trim (w : ∀ i,0 ≤ μ i) (b : ∑ i,μ i=1)
    (l : 0<c) (u : 0≤a) (q : 2*c < prob μ (·∈G))
    (x : Light μ X D G a) (y : Light μ Y D G a) :
    ∃ T : Finset Ω,T ⊆ G ∧ 0<prob μ (·∈T) ∧
      (∀ i,0 ≤ renorm μ T i) ∧ (∑ i,renorm μ T i)=1 ∧
      Atoms (renorm μ T) X D (a/c) ∧ Atoms (renorm μ T) Y D (a/c) := by
  obtain ⟨T,t,j⟩ := exists_max_image G.powerset (profit μ X Y c)
    ⟨G,mem_powerset.mpr le_rfl⟩
  have z := mem_powerset.mp t
  have h : 0 < profit μ X Y c T := by
    refine lt_of_lt_of_le ?_ (j G (mem_powerset.mpr le_rfl))
    have A : cost μ X G ≤ 1 := prob_one w b _
    have B : cost μ Y G ≤ 1 := prob_one w b _
    unfold profit
    linarith only [q,mul_le_mul_of_nonneg_left A l.le,mul_le_mul_of_nonneg_left B l.le]
  have p : 0 < prob μ (·∈T) :=
    h.trans_le (sub_le_self _ (mul_nonneg l.le (add_nonneg (prob_nn w _) (prob_nn w _))))
  have g : ∀ R ⊆ T,profit μ X Y c R ≤ profit μ X Y c T :=
    fun R s => j R (mem_powerset.mpr (s.trans z))
  have r : ∀ R ⊆ T,profit μ Y X c R ≤ profit μ Y X c T := by
    intro R h
    simpa only [profit,add_comm] using g R h
  refine ⟨T,z,p,fun i => div_nonneg (mul_nonneg (w i) (mark_nn _)) p.le,?_,
    x.atoms w l u z p (regular w l g),y.atoms w l u z p (regular w l r)⟩
  unfold renorm
  rw [←sum_div]
  exact div_self p.ne'

variable [Fintype I] {B : I → ℕ} {S : Finset ℕ}
    {H m n : ℕ} {η τ δ : ℝ} {W V : Channel} {A : Box}

/-- Even the mass of the good part of the distribution has to be small. -/
theorem Scale.rare (g : Scale S H m η τ δ)
    (d : ∀ i,B i≤H) (y : Function.Injective B)
    (w : ∀ i,0 ≤ μ i) (b : ∑ i,μ i=1) (u : 0≤a)
    (f : Light μ X D G a) (r : Light μ Y D G a)
    (e : ∀ o,∀ p∈S,Y o p=W.act (B (D o)) (X o) p)
    (l : ∀ o,∀ p∈S,X o p=V.act (B (D o)) (Y o) p)
    (h : narrow S η A) (t : 2<(n:ℝ)*τ) (v : 0<c)
    (z : bound (Fintype.card I) (a/c) δ n<1)
    (j : ∀ o∈G,inside S A (Y o)) :
    prob μ (·∈G) ≤ 2*c := by
  by_contra! q
  obtain ⟨T,i,p,m₀,m₁,x₀,y₀⟩ := trim w b v u q f r
  have k := g.barrier d y m₀ m₁ (div_nonneg u v.le) x₀ y₀ e l h t
  have a : amount S A (renorm μ T) Y=1 := by
    rw [amount,normalized,restricted]
    have r : (fun o => o∈T ∧ inside S A (Y o))=(fun o => o∈T) := by
      ext o
      exact ⟨And.left,fun h => ⟨h,j o (i h)⟩⟩
    rw [r,div_self p.ne']
  exact z.not_ge (a ▸ k)

#print axioms profit
#print axioms Regular
#print axioms Light
#print axioms restricted
#print axioms normalized
#print axioms regular
#print axioms Light.atoms
#print axioms trim
#print axioms Scale.rare

end
end SigmaObsidianShrink

/-!
An explicit threshold for the two-sided sampling bound.
-/
namespace SigmaObsidianShrink
noncomputable section
open Finset SigmaObsidianSieve
open scoped Classical

variable {M n : ℕ} {a δ R B : ℝ}

lemma bound_step (n : ℕ) (p : 0<M) (z : 0<δ)
    (j : 0≤a) (h : 2*(a*M)^2≤B) :
    (bound M a δ (n+1))^2 ≤ B * max (1/(M*δ)) (bound M a δ n) := by
  have u : (0:ℝ)<M := by exact_mod_cast p
  have k : 0≤(M:ℝ)/δ+(M:ℝ)^2*bound M a δ n := by
    have k := bound_nn j δ M n
    positivity
  rw [bound,mul_pow,Real.sq_sqrt k]
  let T := max (1/(M*δ)) (bound M a δ n)
  have t : 0≤T := le_trans (by positivity : (0:ℝ) ≤ 1/(M*δ)) (le_max_left _ _)
  calc
    _ = (a*M)^2 * (1/(M*δ) + bound M a δ n) := by field_simp
    _ ≤ (a*M)^2 * (T + T) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) (le_max_right _ _)) (sq_nonneg _)
    _ = 2*(a*M)^2 * T := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h t

lemma bound_power (n : ℕ) (p : 0<M) (z : 0<δ) (j : 0≤a)
    (r : 1 ≤ M*δ) (b : 1≤B) (h : 2*(a*M)^2≤B) :
    (bound M a δ n)^(2^n) ≤ B^(2^n-1) * (1/(M*δ)) := by
  let T : ℝ := 1/(M*δ)
  have t : 0≤T := by unfold T; positivity
  have s : T≤1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) r |>.trans_eq (by norm_num)
  have q : 0≤B := zero_le_one.trans b
  induction n with
  | zero => simpa [bound,T] using t
  | succ n ih =>
    have e : 0 < 2^n := by positivity
    have a₀ : (max T (bound M a δ n))^(2^n) ≤ B^(2^n-1) * T := by
      rcases le_total T (bound M a δ n) with k|k
      · rw [max_eq_right k]
        exact ih
      rw [max_eq_left k]
      exact (pow_le_of_le_one t s e.ne').trans (le_mul_of_one_le_left t (one_le_pow₀ b))
    rw [pow_succ' 2 n,pow_mul,show 2*2^n-1=2^n+(2^n-1) by omega,pow_add,mul_assoc]
    refine le_trans (pow_le_pow_left₀ (sq_nonneg _) (bound_step n p z j h) _) ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left a₀ (pow_nonneg q _)

theorem threshold (n : ℕ) (z : 0<δ) (j : 0≤a)
    (h : (max 1 (2*(a*M)^2))^(2^n-1) < M*δ) :
    bound M a δ n<1 := by
  have w : 1 ≤ max 1 (2*(a*M)^2) := le_max_left ..
  have r : 1<M*δ := lt_of_le_of_lt (one_le_pow₀ w) h
  have u : 0<M*δ := lt_trans zero_lt_one r
  have p : 0<M := by
    by_contra! q
    have d : M=0 := by omega
    simp [d] at u
  have s := bound_power n p z j r.le w (le_max_right ..)
  by_contra! b
  have v := (one_le_pow₀ b).trans s
  rw [mul_one_div,le_div_iff₀ u,one_mul] at v
  exact h.not_ge v

variable {I Ω : Type} [Fintype I] [Fintype Ω] {D : Ω → I} {c : ℝ}
    {X Y : Ω → State} {μ : Ω → ℝ} {G : Finset Ω} {b : I → ℕ} {S : Finset ℕ}
    {H m : ℕ} {η τ : ℝ} {W V : Channel} {A : Box}

/-- Explicit condition with no recurrence in the hypotheses. -/
theorem Scale.limited (g : Scale S H m η τ δ)
    (d : ∀ i,b i≤H) (y : Function.Injective b)
    (w : ∀ i,0 ≤ μ i) (q : ∑ i,μ i=1) (u : 0≤a)
    (f : Light μ X D G a) (r : Light μ Y D G a)
    (e : ∀ o,∀ p∈S,Y o p=W.act (b (D o)) (X o) p)
    (l : ∀ o,∀ p∈S,X o p=V.act (b (D o)) (Y o) p)
    (h : narrow S η A) (t : 2<(n:ℝ)*τ) (v : 0<c)
    (z : (max 1 (2*(a/c*Fintype.card I)^2))^(2^n-1) < Fintype.card I*δ)
    (j : ∀ o∈G,inside S A (Y o)) :
    prob μ (·∈G) ≤ 2*c :=
  g.rare d y w q u f r e l h t v (threshold n g.atom (div_nonneg u v.le) z) j

#print axioms bound_step
#print axioms bound_power
#print axioms threshold
#print axioms Scale.limited

end
end SigmaObsidianShrink

/-!
Disintegration over a phase parameter common to the two endpoints.
No bound on the number of phases is needed.
-/
namespace SigmaObsidianShrink
noncomputable section
open Finset SigmaObsidianSieve
open scoped Classical

variable {I Ω J K : Type} [Fintype Ω] {D : Ω → I} {a c : ℝ}
variable {X Y : Ω → State} {μ : Ω → ℝ} {G T : Finset Ω}
variable {L : Ω → J} {R : Ω → K}

def Phased (μ : Ω → ℝ) (L : Ω → J) (X : Ω → State)
    (D : Ω → I) (G : Finset Ω) (a : ℝ) :=
  ∀ j x i,prob μ (fun o => o∈G ∧ L o=j ∧ X o=x ∧ D o=i) ≤
    a*prob μ (fun o => L o=j ∧ X o=x)

lemma Phased.transfer (f : Phased μ L X D G a)
    (h : ∀ i j,L i=L j ↔ R i=R j) :
    Phased μ R X D G a := by
  intro k x i
  by_cases u : ∃ i,R i=k
  · obtain ⟨o,rfl⟩ := u
    simpa only [← h] using f (L o) x i
  have z : ∀ o,R o≠k := not_exists.mp u
  have d : ∀ o,¬ (o∈G ∧ R o=k ∧ X o=x ∧ D o=i) := fun o v => z o v.2.1
  have e : ∀ o,¬ (R o=k ∧ X o=x) := fun o v => z o v.1
  rw [prob_false d,prob_false e,mul_zero]

def sectionAt (L : Ω → J) (j : J) := univ.filter (fun o => L o=j)

@[simp] lemma mem_sectionAt {o : Ω} {j : J} : o∈sectionAt L j ↔ L o=j :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma Phased.localize (f : Phased μ L X D G a) (j : J) (w : ∀ i,0 ≤ μ i) :
    Light (renorm μ (sectionAt L j)) X D (G ∩ sectionAt L j) a := by
  intro x i
  rw [restricted,normalized,normalized,restricted,restricted,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (prob_nn w _)
  have e : (fun o => o∈sectionAt L j ∧ o∈G ∩ sectionAt L j ∧ X o=x ∧ D o=i) =
      (fun o => o∈G ∧ L o=j ∧ X o=x ∧ D o=i) := by
    ext o
    simp only [mem_inter,mem_sectionAt]
    tauto
  rw [e]
  simpa only [mem_sectionAt] using f j x i

lemma aggregate (w : ∀ i,0 ≤ μ i) (b : ∑ i,μ i=1)
    (s : ∀ j,0 < prob μ (·∈sectionAt L j) →
      prob (renorm μ (sectionAt L j)) (·∈G ∩ sectionAt L j) ≤ c) :
    prob μ (·∈G) ≤ c := by
  have h (o : Ω) : L o∈univ.image L := mem_image.mpr ⟨o,mem_univ _,rfl⟩
  have t : prob μ (fun _ => True) = 1 := by simp [prob,mark,b]
  rw [split_prob L _ μ h] at t
  rw [split_prob L _ μ h]
  conv => rhs; rw [←mul_one c,←t,mul_sum]
  apply sum_le_sum
  intro j _
  simp only [and_true,←mem_sectionAt]
  rcases (prob_nn w (·∈sectionAt L j)).eq_or_lt with z|z
  · rw [←z,mul_zero]
    exact (prob_le w (fun _ q => q.1)).trans z.ge
  have u := s j z
  rw [normalized,restricted,div_le_iff₀ z] at u
  refine le_trans ?_ u
  exact prob_le w fun _ q => ⟨q.1,mem_inter.mpr ⟨q.2,q.1⟩⟩

variable [Fintype I] {B : I → ℕ} {S : Finset ℕ}
    {H m n : ℕ} {η τ δ : ℝ} {W V : Channel} {A : J → Box}

/-- The box may depend on both endpoint phases, provided each determines the other. -/
theorem Scale.phased (g : Scale S H m η τ δ)
    (d : ∀ i,B i≤H) (y : Function.Injective B)
    (w : ∀ i,0 ≤ μ i) (q : ∑ i,μ i=1) (u : 0≤a)
    (f : Phased μ L X D G a) (r : Phased μ R Y D G a)
    (same : ∀ i j,L i=L j ↔ R i=R j)
    (e : ∀ o,∀ p∈S,Y o p=W.act (B (D o)) (X o) p)
    (l : ∀ o,∀ p∈S,X o p=V.act (B (D o)) (Y o) p)
    (h : ∀ j,narrow S η (A j)) (t : 2<(n:ℝ)*τ) (v : 0<c)
    (z : (max 1 (2*(a/c*Fintype.card I)^2))^(2^n-1) < Fintype.card I*δ)
    (j : ∀ o∈G,inside S (A (L o)) (Y o)) :
    prob μ (·∈G) ≤ 2*c := by
  apply aggregate (L:=L) w q
  intro k p
  have m₀ : ∀ o,0 ≤ renorm μ (sectionAt L k) o :=
    fun o => div_nonneg (mul_nonneg (w o) (mark_nn _)) p.le
  have m₁ : (∑ o,renorm μ (sectionAt L k) o) = 1 := by
    unfold renorm
    rw [←sum_div]
    exact div_self p.ne'
  refine g.limited d y m₀ m₁ u (f.localize k w)
    ((r.transfer (fun i j => (same i j).symm)).localize k w) e l (h k) t v z ?_
  intro o x
  obtain ⟨a,b⟩ := mem_inter.mp x
  rw [←mem_sectionAt.mp b]
  exact j o a

#print axioms Phased
#print axioms Phased.transfer
#print axioms Phased.localize
#print axioms aggregate
#print axioms Scale.phased

end
end SigmaObsidianShrink

/-!
Application to a transported set of forbidden origins. A phase is
a vector of units, one per prime. A common affine step transports
the set by acting on its center and multiplying its phase.
-/
namespace SigmaObsidianShrink
noncomputable section
open Finset SigmaObsidianSieve
open scoped Classical

abbrev Phase := ∀ p : ℕ,(ZMod p)ˣ

def forward (k d : Phase) : Channel where
  f := fun p => (k p).mulLeft
  g := fun p => (d p).mulLeft

def backward (k d : Phase) : Channel where
  f := fun p => ((k p)⁻¹).mulLeft
  g := fun p => (d p).mulLeft.trans (((k p)⁻¹).mulLeft.trans (Equiv.neg _))

def translate (A : Box) (x : State) (L : Phase) : Box :=
  fun p => (A p).image (fun z => x p+(L p).val*z)

def centers (A : Box) (L : Phase) : Box :=
  fun p => (A p).image (fun z => -((L p).val*z))

variable {I Ω : Type} [Fintype I] [Fintype Ω] {D : Ω → I} {a c : ℝ}
    {X Y : Ω → State} {μ : Ω → ℝ} {G : Finset Ω} {B : I → ℕ} {S : Finset ℕ}
    {H m n : ℕ} {η τ δ : ℝ} {A : Box} {L R : Ω → Phase} {k d : Phase}

lemma inverse_act {x y : State} {p b : ℕ}
    (e : y p=(k p).val*x p+(d p).val*(b:ZMod p)) :
    x p = (backward k d).act b y p := by
  change x p= ((k p)⁻¹).val*y p + -(((k p)⁻¹).val*((d p).val*(b:ZMod p)))
  rw [e,mul_add,(k p).inv_mul_cancel_left]
  abel

lemma narrow_centers (h : narrow S η A) (L : Phase) : narrow S η (centers A L) :=
  fun p hp => (add_le_add (Nat.cast_le.mpr card_image_le) le_rfl).trans (h p hp)

lemma center_in {L : Phase} {x : State} (j : ∀ p∈S,0∈translate A x L p) :
    inside S (centers A L) x := by
  intro p hp
  obtain ⟨z,r,t⟩ := mem_image.mp (j p hp)
  exact mem_image.mpr ⟨z,r,(eq_neg_of_add_eq_zero_left t).symm⟩

omit [Fintype Ω] in
lemma same_phase (h : ∀ o,R o=k*L o) (i j : Ω) : R i=R j ↔ L i=L j := by
  rw [h,h,mul_right_inj]

lemma transport {p b : ℕ} {x y : State} {L R : Phase}
    (e : y p=(k p).val*x p+(d p).val*(b:ZMod p))
    (r : R=k*L) :
    translate A y R p =
      (translate A x L p).image (fun z => (k p).val*z+(d p).val*(b:ZMod p)) := by
  unfold translate
  rw [image_image,r,e]
  apply image_congr
  intro z _
  simp only [Function.comp_apply,Pi.mul_apply,Units.val_mul]
  ring

/-- A finite, quantitative obstruction. Only an upper bound on the number of
forbidden origins is needed, since each transported set must contain zero. -/
theorem Scale.balanced (g : Scale S H m η τ δ)
    (s : ∀ i,B i≤H) (y : Function.Injective B)
    (w : ∀ i,0 ≤ μ i) (q : ∑ i,μ i=1) (u : 0≤a)
    (f : Phased μ L X D G a) (r : Phased μ R Y D G a)
    (p : ∀ o,R o=k*L o)
    (e : ∀ o,∀ p∈S,Y o p=(k p).val*X o p+(d p).val*(B (D o):ZMod p))
    (h : narrow S η A) (t : 2<(n:ℝ)*τ) (v : 0<c)
    (z : (max 1 (2*(a/c*Fintype.card I)^2))^(2^n-1) < Fintype.card I*δ)
    (j : ∀ o∈G,∀ p∈S,0∈translate A (Y o) (R o) p) :
    prob μ (·∈G) ≤ 2*c := by
  refine g.phased (W:=forward k d) (V:=backward k d) (A:=fun l => centers A (k*l))
    s y w q u f r (fun i j => (same_phase p i j).symm) e
    (fun o p hp => inverse_act (e o p hp)) (fun _ => narrow_centers h _) t v z ?_
  intro o ho
  rw [←p o]
  exact center_in (j o ho)

#print axioms forward
#print axioms backward
#print axioms translate
#print axioms inverse_act
#print axioms center_in
#print axioms transport
#print axioms Scale.balanced

end
end SigmaObsidianShrink
