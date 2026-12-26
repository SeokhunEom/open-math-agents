import SigmaQuarticGrowthAll

/-! Bound the two generators of the differential field by the initial height. -/

/- The divisibility envelope controls the height of every leading coefficient at a fixed index. -/

namespace SigmaQuarticHeight
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum
open SigmaPetrel (Point Path)
open SigmaAnhinga (size size_pos)
open SigmaKittiwake (translate segment)
open SigmaRedpoll (Splits skip margin)
open SigmaAlbatross (Range Tail ceiling)
variable {L G M : ℤ} {t i j k n r : ℕ} {X : ℕ → Point L t}
variable {s : ℕ → Sample}
open SigmaQuarticGrowth

lemma compare (w : Sample) (z : i+1≤ w.length) :
    log (size (w.X (i+1)):ℝ) ≤ log (size (w.X 1):ℝ)+2*log (w.M:ℝ) := by
  have h := SigmaAnhinga.height_dvd w.path w.posG.ne' w.posM.ne' w.split w.finish
    (Nat.succ_le_succ (Nat.zero_le i)) z
  have a := size_pos (w.X 1)
  have b := w.posM
  have q := Int.le_of_dvd (mul_pos a (pow_pos b _)) h
  have d : (0:ℝ)< size (w.X 1) := by exact_mod_cast a
  have f : (0:ℝ)< w.M := by exact_mod_cast b
  have y := Real.log_le_log (by exact_mod_cast size_pos _ :
    (0:ℝ)< size (w.X (i+1))) (by exact_mod_cast q :
      (size (w.X (i+1)):ℝ)≤ (size (w.X 1):ℝ)*(w.M:ℝ)^2)
  rw [Real.log_mul d.ne' (pow_ne_zero _ f.ne'),Real.log_pow] at y
  norm_num at y
  exact y

lemma bound_b (h : Data u s) (i : ℕ) :
    ∀ᶠ n in u, height ((s n).row i).b ≤ 2*start s n := by
  filter_upwards [h.long.eventually (eventually_ge_atTop (i+1)),h.aux 1 one_pos,h.b i 1 one_pos]
    with n z a b
  have t : mass s i n≤ start s n+2*volume (factor s n) := by
    unfold factor
    rw [mass_log,start_log,volume_int]
    exact compare _ z
  unfold mass volume at t
  unfold archB at b
  unfold volume at a
  linarith

#print axioms compare
#print axioms bound_b

end
end SigmaQuarticHeight

/- The touch parameter is an integer minus an integer divided by the slope. Its denominator is controlled by the fourth power transition. -/

namespace SigmaQuarticHeight
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum
open SigmaPetrel (Point Path)
open SigmaAnhinga (size size_pos)
open SigmaKittiwake (translate segment)
open SigmaRedpoll (Splits skip margin)
open SigmaAlbatross (Range Tail ceiling)
variable {L G M : ℤ} {t i j k n r : ℕ} {X : ℕ → Point L t}
variable {s : ℕ → Sample}
open SigmaQuarticGrowth

lemma slope_bound {A B : Row ℚ} (h : Step A B) :
    4*height A.m ≤ height A.b+height B.b := by
  have e : B.b≠0 := left_ne_zero_of_mul (h.lead ▸ h.b : B.b*A.m^4≠0)
  have z : A.b/B.b=A.m^4 := (div_eq_iff e).mpr ((mul_comm ..).trans h.lead).symm
  have l := height_div_le A.b B.b
  rw [z,height_pow] at l
  norm_num at l
  exact l

lemma unit_difference {A B : Row ℚ} (h : Step A B) (f : B.q≠0) (p : Nat.Primes)
    (a : 0≤ padicValRat p A.q) (b : 0≤ padicValRat p B.q) :
    max (-padicValRat p A.w) 0 ≤ max (padicValRat p A.m) 0 := by
  by_cases z : A.w=0
  · rw [z,padicValRat.zero]
    omega
  let : Fact p.val.Prime := ⟨p.property⟩
  have l : B.q/A.m=A.q-A.w := (div_eq_iff h.m).mpr ((mul_comm ..).trans h.touch).symm
  have e : A.q + -(B.q/A.m)=A.w := by rw [l];ring
  have r := padicValRat.min_le_padicValRat_add (p:=p.val) (e ▸ z : A.q + -(B.q/A.m)≠0)
  rw [e,padicValRat.neg,padicValRat.div f h.m] at r
  omega

lemma lower_bound (w : Sample) (z : i+1< w.length) :
    debt (w.row i).w ≤ 2*height (w.row i).m := by
  apply le_trans _ (pos_le _)
  apply (negative _).le (positive _)
  intro p
  exact unit_difference (read_step w.positive w.path z) (read_q w.X (i+1+1)) p
    (q_order p _ _) (q_order p _ _)

#print axioms slope_bound
#print axioms unit_difference
#print axioms lower_bound

end
end SigmaQuarticHeight

/- Only an upper bound for the real size of the touch parameter is needed. -/

namespace SigmaQuarticHeight
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum
open SigmaPetrel (Point Path)
open SigmaAnhinga (size size_pos)
open SigmaKittiwake (translate segment)
open SigmaRedpoll (Splits skip margin)
open SigmaAlbatross (Range Tail ceiling)
variable {L G M : ℤ} {t i j k n r : ℕ} {X : ℕ → Point L t}
variable {s : ℕ → Sample}
open SigmaQuarticGrowth

lemma norm_lower (A : Row ℚ) : |(A.w:ℝ)|≤ (A.D:ℝ) := by
  unfold Row.D
  push_cast
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (A.w:ℝ),sq_nonneg ((A.w:ℝ)+1)]

lemma upper_bound {A : Row ℚ} (g : Basic A) :
    height A.w ≤ debt A.w + |realLog A.b| + |realLog A.U| := by
  by_cases z : A.w=0
  · unfold debt volume
    rw [z,show realLog 0=0 by simp [realLog],abs_zero]
    linarith [abs_nonneg (realLog A.b),abs_nonneg (realLog A.U)]
  have p : (A.w:ℝ)≠0 := by exact_mod_cast z
  have q : (A.D:ℝ)≠0 := by exact_mod_cast g.d
  have e : (A.b:ℝ)≠0 := by exact_mod_cast g.b
  have v : realLog A.w ≤ realLog A.D := by
    unfold realLog
    rw [←Real.log_abs (A.w:ℝ)]
    exact Real.log_le_log (abs_pos.mpr p) (norm_lower A)
  have m : realLog A.U = realLog A.b + 2*realLog A.D := by
    unfold realLog Row.U
    push_cast
    rw [Real.log_mul e (pow_ne_zero _ q),Real.log_pow]
    norm_num
  unfold debt volume
  rw [abs_eq_max_neg]
  rcases le_total 0 (realLog A.w) with a|a
  · rw [max_eq_left (by linarith : -realLog A.w≤ realLog A.w)]
    linarith [neg_le_abs (realLog A.b),le_abs_self (realLog A.U)]
  rw [max_eq_right (by linarith : realLog A.w≤ -realLog A.w)]
  linarith [abs_nonneg (realLog A.b),abs_nonneg (realLog A.U)]

#print axioms norm_lower
#print axioms upper_bound

end
end SigmaQuarticHeight

/- Both generators belong to the bounded-height subfield at the starting scale. -/

namespace SigmaQuarticHeight
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum
open SigmaPetrel (Point Path)
open SigmaAnhinga (size size_pos)
open SigmaKittiwake (translate segment)
open SigmaRedpoll (Splits skip margin)
open SigmaAlbatross (Range Tail ceiling)
variable {L G M : ℤ} {t i j k n r : ℕ} {X : ℕ → Point L t}
variable {s : ℕ → Sample}
open SigmaQuarticGrowth

lemma bound_w (h : Data u s) (i : ℕ) :
    ∀ᶠ n in u, height ((s n).row i).w ≤ 4*start s n := by
  filter_upwards [h.long.eventually (eventually_gt_atTop (i+1)),
    bound_b h i,bound_b h (i+1),h.b i 1 one_pos,h.U i 1 one_pos] with n l a b f g
  have e : Step ((s n).row i) ((s n).row (i+1)) :=
    read_step (s n).positive (s n).path l
  unfold archB at f
  unfold archU at g
  linarith only [slope_bound e,lower_bound (s n) l, upper_bound e.toBasic,a,b,f,g]

open SigmaQuarticPlace Ultrafield
variable {H : ℕ → ℝ}

lemma bounded (p : Tendsto H u atTop) (X : ℕ → ℚ) {C : ℝ}
    (h : ∀ᶠ n in u, height (X n) ≤ C*H n) :
    (germEquiv u ℚ).symm (q u X) ∈ bddHeight p := by
  have l : SigmaVojta.liftQ u X=(germEquiv u ℚ).symm (q u X) :=
    (germEquiv u ℚ).eq_symm_apply.mpr (germEquiv_mk ..)
  refine mem_bddHeight.mpr ⟨C,?_⟩
  filter_upwards [mk_eq_iff.mp l,h] with n a b
  exact a ▸ b

theorem small (h : Data u s) (i : ℕ) :
    (germEquiv u ℚ).symm (rows u (tracks s) i).w ∈ bddHeight h.grow ∧
    (germEquiv u ℚ).symm (rows u (tracks s) i).b ∈ bddHeight h.grow :=
  ⟨bounded h.grow _ (bound_w h i),bounded h.grow _ (bound_b h i)⟩

#print axioms bound_w
#print axioms bounded
#print axioms small

end
end SigmaQuarticHeight
