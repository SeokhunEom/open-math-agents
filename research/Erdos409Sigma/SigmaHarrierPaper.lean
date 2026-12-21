import SigmaCondorPaper
import SigmaOspreyPaper

/-! Equivalence of R2.H2 and a criterion for localized revisits of prime divisors. -/

/-! The repeated-visit bound for a counterexample to the squarefree-iterate step. -/

namespace SigmaHarrier
noncomputable section
open Finset Filter Real
open SigmaOsprey
open SigmaCondor (Admissible proper prime growth)
open SigmaVojta.Orbit (Chain)
open scoped Classical
variable {N M d i j k a p L r : ℕ} {x : ℕ → ℕ}

lemma path (s : Chain x) : Path x := ⟨s.inc,s.gt,s.edge,s.allowed⟩

theorem required (s : Chain x) : ∃ d : ℕ, 0< d ∧ recurrence x d := by
  obtain ⟨d,h,T,v⟩ := growth s (SigmaCondor.no_squarefree s)
  exact ⟨d,h,(path s).local_excess h ⟨T,fun j w => (v j w).le⟩⟩

def quiet (x : ℕ → ℕ) :=
  ∀ m : ℕ, 0< m → ∃ δ : ℝ, 0<δ ∧ δ<1 ∧ ∃ᶠ N : ℕ in atTop,
    ∃ a k L r : ℕ, 0< L ∧ 0< k ∧ N≤ a*L ∧ ((a:ℝ)+k)*r≤(log N)^(1-δ) ∧
    m * excess N (x N) (fun p => (cluster x N L k r p).card)≤ log N

theorem incompatible (s : Chain x) (q : quiet x) : False := by
  obtain ⟨d,h,z⟩ := required s
  obtain ⟨δ,e,w,u⟩ := q (2*(5*d+1)) (by omega)
  obtain ⟨N,⟨a,k,L,r,l,t,j,b,g⟩,m,n⟩ :=
    (u.and_eventually ((z δ e).and (eventually_gt_atTop 1))).exists
  have v := log_le_log (by positivity : 0<(N:ℝ))
    (show (N:ℝ)≤ x N by exact_mod_cast s.inc.id_le N)
  have f := m a k L r l t j (b.trans
    (rpow_le_rpow (log_nonneg (by exact_mod_cast n.le)) v (by linarith)))
  push_cast at g
  exact (not_lt_of_ge (g.trans v)) f

#print axioms path
#print axioms required
#print axioms incompatible
end
end SigmaHarrier

/-! Once a prime is reached no later position is a fifth-root visit. -/

namespace SigmaHarrier
noncomputable section
open Finset Filter Real
open SigmaOsprey
open SigmaCondor (Admissible proper prime growth)
open SigmaVojta.Orbit (Chain)
open scoped Classical
variable {N M d i j k a p L r : ℕ} {x : ℕ → ℕ}

lemma before (y : Admissible x) (v : (x i).Prime) (q : p.Prime) (N : ℕ) :
  visits x N p ⊆ range i := by
  intro j h
  obtain ⟨_,d,u⟩ := mem_filter.mp h
  rw [mem_range]
  by_contra! g
  have t := SigmaCondor.fixed y v j g
  rw [t] at d u
  have e := (Nat.prime_dvd_prime_iff_eq q v).mp d
  rw [←e] at u
  exact (not_lt_of_ge u) (by simpa only [pow_one] using Nat.pow_lt_pow_right q.one_lt (by decide : 1<5))

lemma empty (y : Admissible x) (v : (x i).Prime) (q : p.Prime) (N L k : ℕ) :
    cluster x N L k (i+1) p = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro j h
  have b := (mem_filter.mp h).2.1
  have m := card_le_card (before y v q N)
  rw [card_range] at m
  exact (Nat.not_succ_le_self i) (b.trans ((card_le_card (filter_subset _ _)).trans m))

lemma zero (y : Admissible x) (v : (x i).Prime) (N L k : ℕ) :
    excess N (x N) (fun p => (cluster x N L k (i+1) p).card)=0 := by
  apply sum_eq_zero
  intro p hp
  have q := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have z := log_nonneg (by exact_mod_cast q.one_le : (1:ℝ)≤ p)
  dsimp only
  rw [empty y v q,card_empty,Nat.cast_zero,zero_sub,max_eq_left (by linarith),zero_mul]

#print axioms before
#print axioms empty
#print axioms zero
end
end SigmaHarrier

/-! A criterion for R2.H2 expressed entirely through clustered visits. -/

namespace SigmaHarrier
noncomputable section
open Finset Filter Real
open SigmaOsprey
open SigmaCondor (Admissible proper prime growth)
open SigmaVojta.Orbit (Chain)
open scoped Classical
variable {N M d i j k a p L r : ℕ} {x : ℕ → ℕ}

theorem quiet_of_prime (y : Admissible x) (v : (x i).Prime) : quiet x := by
  intro m _
  have e : (0:ℝ)<1-1/2 := by norm_num
  have u : Tendsto (fun N : ℕ => (log N)^((1:ℝ)-1/2)) atTop atTop :=
    (tendsto_rpow_atTop e).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨1/2,by norm_num,by norm_num,Eventually.frequently ?_⟩
  filter_upwards [u.eventually (eventually_ge_atTop
    ((((1:ℕ):ℝ)+(1:ℕ))*((i+1:ℕ):ℝ))),eventually_gt_atTop 0] with N h g
  refine ⟨1,1,N,i+1,g,by decide,by simp,h,?_⟩
  rw [zero y v,mul_zero]
  exact log_nonneg (by exact_mod_cast g : (1:ℝ)≤ N)

theorem quiet_iff (y : Admissible x) : quiet x ↔ ∃ i,Squarefree (x i) := by
  constructor
  · intro q
    by_contra! c
    exact incompatible (proper y fun i p => c i p.squarefree) q
  intro h
  obtain ⟨i,v⟩ := prime y h
  exact quiet_of_prime y v

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem target_iff_local :
    (∀ n : ℕ,1< n →
      (∀ i a b : ℕ,(fun m : ℕ => σ 1 m - 1)^[i] n=a*b → a.Coprime b →
        a%12∈({0,1,4,9} : Finset ℕ)) →
      ∃ i : ℕ,Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)) ↔
      ∀ x : ℕ → ℕ,Admissible x → quiet x :=
  SigmaCondor.criterion quiet_iff

#print axioms quiet_of_prime
#print axioms quiet_iff
#print axioms target_iff_local
end
end SigmaHarrier
