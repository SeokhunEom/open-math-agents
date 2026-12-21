import SigmaMagpiePaper

/-! Uniform obstruction to integral paths with a fixed number of centers and varying slopes. -/

/-! If no denominator shrinks to zero at a given place, its local contribution is bounded. -/

namespace SigmaSwift
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)
open SigmaNightjar
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open ArithmeticJacobian
open Real (log exp)
open SigmaMagpie (arbitrary Light)
variable {D A : ℕ → ℕ → ℕ} {B J L n m : ℕ} {d a : ℕ → ℕ}

lemma shrinks (p : FinPlace ℚ) (h : Block l (N u d)) (k : Block l (N u a))
    (b : ∀ᶠ i in u,d i ∣ a i) :
    SigmaOriole.norm p V (N u a) ≤ SigmaOriole.norm p V (N u d) := by
  rw [←NNReal.coe_le_coe,SigmaOriole.eval _ _ k.2.1,SigmaOriole.eval _ _ h.2.1,Real.exp_le_exp]
  apply le_of_tendsto_of_tendsto (SigmaOriole.limit p (l:=l) k.1)
    (SigmaOriole.limit p (l:=l) h.1)
  filter_upwards [rep_nat u d,rep_nat u a,b,ne_rep k.2.1,
    (rate_top l).eventually (eventually_ge_atTop 0)] with i hd ha t w z
  rw [ha] at w
  rw [SigmaOriole.loc,SigmaOriole.loc,hd,ha]
  refine div_le_div_of_nonneg_right (Real.log_le_log (p.abv.pos w) ?_) z
  obtain ⟨c,e⟩ := t
  rw [e,Nat.cast_mul,map_mul]
  have r := ord.unit_bound p c
  rw [Int.cast_natCast] at r
  exact mul_le_of_le_one_right (p.abv.nonneg _) r

lemma price (s : ∀ n,Block l (N u (D n)))
    (m : ∀ n k,n ≤ k → ∀ᶠ i in u,D n i ∣ D k i)
    (f : ∀ p : FinPlace ℚ, ¬Falls (SigmaOriole.norm p V) (fun n => N u (D n)))
    (v : Place ℚ) : ∃ c : ℝ,∀ n,∀ᶠ i in u,localDen ((D n i:ℚ)⁻¹) v ≤ c*rate V i := by
  cases v with
  | inf v => exact ⟨0,fun n => .of_forall fun i => by rw [localDen,zero_mul]⟩
  | fin p =>
    have a := f p
    unfold Falls at a
    push Not at a
    obtain ⟨δ,d,g⟩ := a
    have pos : 0 < (δ:ℝ) := NNReal.coe_pos.mpr d
    refine ⟨max 0 (1-log δ),?_⟩
    intro n
    obtain ⟨j,e,b⟩ := (g.and_eventually (eventually_ge_atTop n)).exists
    have t := (show δ ≤ SigmaOriole.norm p V (N u (D j)) from e).trans
      (shrinks p (s n) (s j) (m n j b))
    rw [←NNReal.coe_le_coe,SigmaOriole.eval _ _ (s n).2.1,←Real.log_le_iff_le_exp pos] at t
    have lt : -(max 0 (1-log δ)) < SigmaOriole.order p V (N u (D n)) :=
      lt_of_lt_of_le (by linarith [le_max_right (0:ℝ) (1-log δ)]) t
    filter_upwards [(SigmaOriole.limit p (l:=l) (s n).1).eventually (lt_mem_nhds lt),
      (rate_top l).eventually (eventually_gt_atTop 0),rep_nat u (D n)] with i a r he
    rw [SigmaOriole.loc,he] at a
    rw [localDen,map_inv₀,Real.log_inv]
    exact max_le (mul_nonneg (le_max_left ..) r.le) (by linarith only [(lt_div_iff₀ r).mp a])

#print axioms shrinks
#print axioms price
end
end SigmaSwift

/-! Divisibility, bounded prime support and unbounded normalized size force convergence at one fixed prime. -/

namespace SigmaSwift
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)
open SigmaNightjar
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open ArithmeticJacobian
open Real (log exp)
open SigmaMagpie (arbitrary Light)
variable {D A : ℕ → ℕ → ℕ} {B J L n m : ℕ} {d a : ℕ → ℕ}

theorem select (l : Tendsto V u atTop) (s : ∀ n,Block l (N u (D n)))
    (m : ∀ n k,n ≤ k → ∀ᶠ i in u,D n i ∣ D k i)
    (r : ∀ n,∀ᶠ i in u,rad (D n i) ≤ B)
    (b : ∀ k : ℕ,∃ n,∀ᶠ i in u,V i^k ≤ D n i) :
    ∃ p : FinPlace ℚ,Falls (SigmaOriole.norm p V) (fun n => N u (D n)) := by
  by_contra! h
  choose c g using price s m h
  obtain ⟨k,a⟩ := exists_nat_gt (∑ v ∈ places B,c v)
  obtain ⟨n,e⟩ := b k
  have t : ∀ᶠ i in u,∀ v ∈ places B,localDen ((D n i:ℚ)⁻¹) v ≤ c v*rate V i :=
    (eventually_all_finset (places B)).mpr fun v _ => g v n
  obtain ⟨i,y,w,q,p,z⟩ := (t.and (e.and ((r n).and
    ((l.eventually (eventually_gt_atTop 0)).and
    ((rate_top l).eventually (eventually_gt_atTop 0)))))).exists
  have lt := log_le_nat (pow_pos p k) w
  rw [Nat.cast_pow,Real.log_pow] at lt
  have u := (supported q ((pow_pos p k).trans_le w)).trans (sum_le_sum y)
  rw [←sum_mul] at u
  exact (mul_lt_mul_of_pos_right a z).not_ge (lt.trans u)

lemma quotient (l : Tendsto V u atTop) (s : Block l x) (b : Block l t) :
    Light l (x/t) :=
  ⟨div_mem s.1 b.1,div_ne_zero s.2.1 b.2.1,
    divide s.2.1 b.2.1 s.2.2.1 b.2.2.1⟩

lemma cancel (l : Tendsto V u atTop) (s : Block l x) (b : Block l t)
    (g : SigmaOriole.norm p V t=1) :
    SigmaOriole.norm p V (x/t)=SigmaOriole.norm p V x := by
  have h := SigmaOriole.mul p (l:=l) (quotient l s b).1 b.1
  rwa [div_mul_cancel₀ _ b.2.1,g,mul_one,eq_comm] at h

#print axioms select
#print axioms quotient
#print axioms cancel
end
end SigmaSwift

/-! Cumulative expansion in bounded time forces decay at infinity. -/

namespace SigmaSwift
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)
open SigmaNightjar
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open ArithmeticJacobian
open Real (log exp)
open SigmaMagpie (arbitrary Light)
variable {D A : ℕ → ℕ → ℕ} {B J L n m : ℕ} {d a : ℕ → ℕ}

open SigmaChestnut (level index)

lemma gain (s : Block l (N u d)) (r : Block l (N u a)) {k : ℕ}
    (h : ∀ᶠ i in u,0 < d i ∧ V i^k*d i^J ≤ a i^J) :
    (k:ℝ) ≤ (J:ℝ)*(level V (N u a)-level V (N u d)) := by
  have lim := (SigmaChestnut.limit (l:=l) r.1 r.2.1).sub (SigmaChestnut.limit (l:=l) s.1 s.2.1)
  apply ge_of_tendsto (lim.const_mul (J:ℝ))
  filter_upwards [h,rep_nat u a,rep_nat u d,l.eventually (eventually_gt_atTop 0),
    (rate_top l).eventually (eventually_gt_atTop 0)] with i e y z g m
  have dp := e.1
  have w := log_le_nat (Nat.mul_pos (pow_pos g k) (pow_pos dp J)) e.2
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at w
  simp only [index,y,z,Rat.cast_natCast,←sub_div,←mul_div_assoc]
  rw [le_div_iff₀ m]
  unfold rate
  linarith only [w]

theorem fall_real (s : ∀ n,Block l (N u (D n))) (r : ∀ n,Block l (N u (A n)))
    (g : ∀ t n : ℕ,t*L ≤ n → ∀ᶠ i in u,0 < D n i ∧ V i^t*D n i^J ≤ A n i^J) :
    Falls (value V) (fun n => N u (D n)/N u (A n)) := by
  intro δ d
  obtain ⟨k,t⟩ := exists_nat_gt (-(J:ℝ)*log δ)
  filter_upwards [eventually_ge_atTop (k*L)] with n e
  have b := gain (s n) (r n) (g k n e)
  have q := quotient l (s n) (r n)
  have a := SigmaChestnut.multiply (l:=l) q.1 (r n).1 q.2.1 (r n).2.1
  rw [div_mul_cancel₀ _ (r n).2.1] at a
  rw [← NNReal.coe_lt_coe,SigmaChestnut.eval _ q.2.1,←Real.lt_log_iff_exp_lt
    (NNReal.coe_pos.mpr d)]
  by_contra! h
  rw [a] at b
  linarith only [b,t,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) J)]

#print axioms gain
#print axioms fall_real
end
end SigmaSwift

/-! A cross-coprime sequence of prefix ratios contracts at a common finite place. -/

namespace SigmaSwift
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)
open SigmaNightjar
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open ArithmeticJacobian
open Real (log exp)
open SigmaMagpie (arbitrary Light)
variable {D A : ℕ → ℕ → ℕ} {B J L n m : ℕ} {d a : ℕ → ℕ}
variable {X : ℕ → U u} {y : U u}

lemma fall_prime (s : ∀ n,Block l (N u (D n))) (a : ∀ n,Block l (N u (A n)))
    (m : ∀ n k,n ≤ k → ∀ᶠ i in u,D n i ∣ D k i)
    (r : ∀ n,∀ᶠ i in u,rad (D n i) ≤ B)
    (b : ∀ k : ℕ,∃ n,∀ᶠ i in u,V i^k ≤ D n i)
    (h : ∀ n k,∀ᶠ i in u,0 < D n i ∧ 0 < A k i ∧ (D n i).Coprime (A k i)) :
    ∃ p : FinPlace ℚ,Falls (SigmaOriole.norm p V) (fun n => N u (D n)/N u (A n)) := by
  obtain ⟨p,v⟩ := SigmaSwift.select l s m r b
  obtain ⟨j,g⟩ := (v 1 zero_lt_one).exists
  refine ⟨p,?_⟩
  intro δ d
  filter_upwards [v δ d] with n t
  rw [cancel l (s n) (a n) (coprime l (s j).1 (a n).1 g (h j n))]
  exact t

def link (Z X : ℕ → U u) (j : ℕ → I) (c : I → U u) :=
  ∀ n,Z (n+1)*(X (n+1)+c (j n))=Z n*(X n+c (j n))

lemma path_small (z : ∀ n,Light l (Z n)) (b : ∀ i,c i ∈ small (rate_top l))
    (s : X 0 ∈ small (rate_top l)) (h : link Z X j c) (n : ℕ) :
    X n ∈ small (rate_top l) := by
  induction n with
  | zero => exact s
  | succ n ih =>
    have e := congrArg (fun x => x/Z (n+1)-c (j n)) (h n)
    rw [mul_div_cancel_left₀ _ (z _).2.1,add_sub_cancel_right] at e
    rw [e]
    exact sub_mem (div_mem (mul_mem (z n).1 (add_mem ih (b _))) (z _).1) (b _)

#print axioms fall_prime
#print axioms path_small
end
end SigmaSwift

/-! At a change of center the normalized sum picks up the difference between consecutive centers. -/

namespace SigmaSwift
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)
open SigmaNightjar
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open ArithmeticJacobian
open Real (log exp)
open SigmaMagpie (arbitrary Light)
variable {D A : ℕ → ℕ → ℕ} {B J L n m : ℕ} {d a : ℕ → ℕ}
variable {X : ℕ → U u} {y : U u}

def tag (j : ℕ → I) : ℕ → Option (I × I)
  | 0 => none
  | k+1 => some (j k,j (k+1))

def jump (X : ℕ → U u) (j : ℕ → I) (c : I → U u) : Option (I × I) → U u
  | none => X 0+c (j 0)
  | some (i,k) => c k-c i

lemma series (h : link Z X j c) (n : ℕ) :
    sums (fun k => Z k * jump X j c (tag j k)) (n+1)=Z n*(X n+c (j n)) := by
  induction n with
  | zero => simp [sums,tag,jump]
  | succ n ih =>
    rw [sums,sum_range_succ,tag,jump]
    unfold sums at ih
    rw [ih,←h n]
    ring

lemma endpoint [Finite I] (z : ∀ n,Light l (Z n)) (b : ∀ i,c i ∈ small (rate_top l))
    (s : X 0 ∈ small (rate_top l)) (m : ∀ n,X n ∈ regular l) (h : link Z X j c)
    (f : Falls (SigmaOriole.norm p V) Z) :
    Falls (SigmaOriole.norm p V) (sums (fun k => Z k * jump X j c (tag j k))) := by
  intro δ d
  let w : U u → ℝ≥0 := SigmaOriole.norm p V
  have t : ∀ᶠ n in atTop,∀ i,w (Z n) < δ/(w (c i)+1) :=
    eventually_all.mpr fun i => f _ (div_pos d (by positivity))
  obtain ⟨n,g⟩ := eventually_atTop.mp t
  filter_upwards [eventually_ge_atTop (n+1)] with k hk
  obtain _|k := k
  · omega
  have a := path_small z b s h k
  rw [series h,SigmaOriole.mul p (l:=l) (z k).1 (add_mem a (b _))]
  apply lt_of_le_of_lt _ ((lt_div_iff₀ (by positivity : 0 < w (c (j k))+1)).mp
    (g k (by omega) (j k)))
  refine mul_le_mul' le_rfl ((SigmaOriole.add p (l:=l) a (b _)).trans ?_)
  exact max_le ((regular_le l p a (m k)).trans (le_add_of_nonneg_left zero_le))
    (le_add_of_nonneg_right zero_le)

#print axioms series
#print axioms endpoint
end
end SigmaSwift

/-! An infinite chain with a finite set of centers is ruled out even if every multiplier is different. -/

namespace SigmaSwift
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)
open SigmaNightjar
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open ArithmeticJacobian
open Real (log exp)
open SigmaMagpie (arbitrary Light)
variable {D A : ℕ → ℕ → ℕ} {B J L n m : ℕ} {d a : ℕ → ℕ}
variable {X : ℕ → U u} {y : U u}

theorem affine [Finite I] (z : ∀ n,Light l (Z n)) (b : ∀ i,c i ∈ small (rate_top l))
    (s : X 0 ∈ small (rate_top l)) (m : ∀ n,X n ∈ regular l) (h : link Z X j c)
    (k : ∀ n, Big (Z n*X n)) (y : ∀ n,Pos (Z n)) (d : ∀ i,Pos (c i))
    (f : Falls (SigmaOriole.norm p V) Z) (g : Falls (value V) Z) : False := by
  have a : ∀ i,jump X j c i ∈ small (rate_top l) := by
    rintro (_|⟨i,t⟩)
    · exact add_mem s (b _)
    exact sub_mem (b _) (b _)
  have w := SigmaMagpie.arbitrary l z a g (endpoint z b s m h f)
  obtain ⟨n,t⟩ := eventually_atTop.mp (w 1 zero_lt_one)
  have v := t (n+1) (Nat.le_succ _)
  rw [series h,mul_add] at v
  exact v.not_ge (real_pos (l:=l) (add_mem (mul_mem (z n).1 (path_small z b s h n))
    (mul_mem (z n).1 (b _))) ((k n).add ((y n).mul (d _))))

lemma ratio_big {nth : ℕ → ℕ} (e : ∀ᶠ i in u,0 < a i ∧ a i ≤ d i*nth i)
    : Big (N u d / N u a * N u nth) := by
  have w : ∀ᶠ i in u,(N u d/N u a).rep i=(N u d).rep i/(N u a).rep i :=
    ratio_eval (RingHom.id _) _ _
  filter_upwards [e,SigmaRelativeBudget.rep_mul (N u d/N u a) (N u nth),
    w,rep_nat u d,rep_nat u a,rep_nat u nth] with i t r y u v b
  rw [r,y,u,v,b,div_mul_eq_mul_div,one_le_div (by exact_mod_cast t.1 : 0 < (a i:ℚ))]
  exact_mod_cast t.2

#print axioms affine
#print axioms ratio_big
end
end SigmaSwift

/-! At any finite scale keep the cumulative inverse slopes and only a finite table of centers. -/

namespace SigmaSwift
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)
open SigmaNightjar (Block Big Pos block int_ne rep_nat Falls)
open Real (log)
variable {B J L n m : ℕ}

structure Data (I : Type) where
  scale : ℕ
  D : ℕ → ℕ
  A : ℕ → ℕ
  X : ℕ → ℕ
  j : ℕ → I
  c : I → ℚ

def Data.ratio (F : Data I) (n : ℕ) := (F.D n:ℚ)/F.A n

structure Run (F : Data I) (B J L m : ℕ) : Prop where
  start : F.X 0 ≤ F.scale^J
  center : ∀ i,0 ≤ F.c i ∧ height (F.c i) ≤ J*log F.scale
  den : ∀ n ≤ m,0 < F.D n ∧ F.D n ≤ F.scale^(J*n) ∧ rad (F.D n) ≤ B
  num : ∀ n ≤ m,0 < F.A n ∧ F.A n ≤ F.scale^(J*n) ∧ rad (F.A n) ≤ B
  clean : ∀ n ≤ m,∀ k ≤ m,(F.D n).Coprime (F.A k)
  chain : ∀ n k,n ≤ k → k ≤ m → F.D n ∣ F.D k
  stretch : ∀ t n,t*L ≤ n → n ≤ m →
    F.scale^t ≤ F.D n ∧ F.scale^t*F.D n^J ≤ F.A n^J
  large : ∀ n ≤ m,F.A n ≤ F.D n*F.X n
  row : ∀ n < m,F.ratio (n+1)*(F.X (n+1)+F.c (F.j n))=F.ratio n*(F.X n+F.c (F.j n))

lemma Run.cut {F : Data I} (h : Run F B J L m) (e : n ≤ m) :
    Run F B J L n :=
  ⟨h.start,h.center,fun _ a => h.den _ (a.trans e),fun _ a => h.num _ (a.trans e),
   fun _ a _ b => h.clean _ (a.trans e) _ (b.trans e),fun _ _ a b => h.chain _ _ a (b.trans e),
   fun _ _ a b => h.stretch _ _ a (b.trans e),fun _ a => h.large _ (a.trans e),
   fun _ a => h.row _ (a.trans_le e)⟩

def col (u : Ultrafilter ℕ) (g : ℕ → ℕ → ℕ) (k : ℕ) := N u (fun i => g i k)

def coeff (u : Ultrafilter ℕ) (F : ℕ → Data I) (i : I) :=
  liftQ u (fun n => (F n).c i)

def weightAt (u : Ultrafilter ℕ) (F : ℕ → Data I) (k : ℕ) :=
  col u (fun n => (F n).D) k / col u (fun n => (F n).A) k

lemma weight_rep (u : Ultrafilter ℕ) (F : ℕ → Data I) (k : ℕ) :
    weightAt u F k = liftQ u (fun i => (F i).ratio k) :=
  (mk_div (fun i => ((F i).D k:ℚ)) (fun i => ((F i).A k:ℚ))).symm

#print axioms Run.cut
#print axioms weight_rep
end
end SigmaSwift

/-! Lift moving finite paths to a single infinite path with the same table size. -/

namespace SigmaSwift
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)
open SigmaNightjar (Block Big Pos block int_ne rep_nat Falls)
open Real (log)
variable {B J L n m : ℕ}
variable {F : ℕ → Data I}

lemma letters [Finite I] (u : Ultrafilter ℕ) (F : ℕ → Data I) :
    ∃ j : ℕ → I,∀ k,∀ᶠ n in u,(F n).j k=j k := by
  refine Classical.axiomOfChoice (β:=fun _ : ℕ => I)
    (r:=fun k i => ∀ᶠ n in u,(F n).j k=i) ?_
  intro k
  have g : ∀ᶠ n in u,∃ i ∈ (Set.univ : Set I),(F n).j k=i :=
    .of_forall fun _ => ⟨_,Set.mem_univ _,rfl⟩
  obtain ⟨i,_,w⟩ := (Ultrafilter.eventually_exists_mem_iff Set.finite_univ).mp g
  exact ⟨i,w⟩

lemma row (g : ∀ n, Run (F n) B J L n) (t : (u:Filter ℕ) ≤ atTop)
    (h : ∀ k,∀ᶠ n in u,(F n).j k=j k) :
    link (weightAt u F) (col u (fun n => (F n).X)) j (coeff u F) := by
  intro k
  rw [weight_rep,weight_rep]
  unfold col N coeff
  rw [←map_add,←map_mul,←map_add,←map_mul]
  apply mk_eq_mk.mpr
  filter_upwards [h k,(eventually_gt_atTop k).filter_mono t] with n r s
  have e := (g n).row k s
  rw [r] at e
  exact e

lemma table (g : ∀ n,Run (F n) B J L n)
    (l : Tendsto (fun n => (F n).scale) u atTop) (i : I) :
    coeff u F i ∈ small (rate_top l) ∧ Pos (coeff u F i) := by
  refine ⟨mk_mem_bddHeight.mpr ⟨J,.of_forall fun n => ((g n).center i).2⟩,?_⟩
  filter_upwards [eventually_rep_mk u (fun n => (F n).c i)] with n h
  exact ((g n).center i).1.trans_eq h.symm

#print axioms letters
#print axioms row
#print axioms table
end
end SigmaSwift

/-! At a fixed size of the center table, the scale and the length cannot both be arbitrarily large. -/

namespace SigmaSwift
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)
open SigmaNightjar (Block Big Pos block int_ne rep_nat Falls)
open Real (log)
variable {B J L n m : ℕ}
variable {F : ℕ → Data I}

set_option maxHeartbeats 700000 in
lemma obstruction [Finite I] (g : ∀ n,Run (F n) B J L n)
    (t : (u:Filter ℕ) ≤ atTop) (l : Tendsto (fun n => (F n).scale) u atTop) : False := by
  let D := fun k i => (F i).D k
  let A := fun k i => (F i).A k
  have w (n) : ∀ᶠ i in u,n ≤ i := (eventually_ge_atTop n).filter_mono t
  have d (n) : Block l (N u (D n)) :=
    block (B:=B) (J:=J*n) l ((w n).mono fun i e => (g i).den n e)
  have a (n) : Block l (N u (A n)) :=
    block (B:=B) (J:=J*n) l ((w n).mono fun i e => (g i).num n e)
  have y (n k) : ∀ᶠ i in u,0 < D n i ∧ 0 < A k i ∧ (D n i).Coprime (A k i) :=
    ((w n).and (w k)).mono fun i e =>
      ⟨((g i).den n e.1).1,((g i).num k e.2).1,(g i).clean _ e.1 _ e.2⟩
  obtain ⟨p,f⟩ := fall_prime (B:=B) d a (fun n k b =>
    (w k).mono fun i e => (g i).chain n k b e)
    (fun n => (w n).mono fun i e => ((g i).den _ e).2.2)
    (fun r => ⟨r*L,(w (r*L)).mono fun i e => ((g i).stretch r _ le_rfl e).1⟩) y
  obtain ⟨j,h⟩ := letters u F
  refine affine (fun n => quotient l (d n) (a n)) (fun i => (table g l i).1)
    (SigmaDouble.nat_small (k:=J) l (.of_forall fun i => (g i).start))
    (fun _ => SigmaDenominators.nat_mem l _) (row g t h) ?_
    (fun n => (Pos.nat _).div (Pos.nat _)) (fun i => (table g l i).2) f ?_
  · exact fun n => ratio_big ((w n).mono fun i e =>
      ⟨((g i).num _ e).1,(g i).large n e⟩)
  exact fall_real (J:=J) (L:=L) d a (fun r n b => (w n).mono fun i e =>
    ⟨((g i).den _ e).1,((g i).stretch r _ b e).2⟩)

theorem uniform (I : Type) [Finite I] (B J L : ℕ) :
    ∃ m : ℕ,∀ F : Data I,m ≤ F.scale → ¬ Run F B J L m := by
  by_contra! h
  choose F w g using h
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have k : (u:Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  apply obstruction g k
  exact tendsto_atTop.2 fun b => ((eventually_ge_atTop b).filter_mono k).mono
    fun n e => e.trans (w n)

#print axioms obstruction
#print axioms uniform
end
end SigmaSwift
