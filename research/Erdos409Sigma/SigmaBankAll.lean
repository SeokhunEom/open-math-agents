import SigmaFrithAll

/-! Bounded-degree polynomial representation for a broad argument just
above exponent one, with an explicit allowance for the accumulated error
from successive differentiations. -/

namespace SigmaBank
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open scoped Classical Topology
open SigmaVojta
open Real (log)
open SigmaVolumeTest SigmaSum
open IntermediateField
open SigmaGenericPair (variableAt)
open SigmaTables (constants constantField)
open SigmaLookup (rate rate_top)
open SigmaDune (base)
open SigmaWalnut (Stock Direction toll)
open SigmaChestnut (level)
open SigmaGale (AtMost both positive close primitive evaluates)
open SigmaExcess (den_eq)
open SigmaDenominators (mem_regular)
open Polynomial
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {P : Derivation ℚ (U u) (U u)} {Y : U u} {k : ℕ} {ε : ℝ}

lemma closed (h : Direction l a P) (y : Y∈base l a) : P Y∈base l a := by
  apply SigmaSharp.preserve (le_acl _) _ y (mem_acl.mp y)
  intro t ht
  have z : (constantField l).adjoinSet {variableAt u a}=
      adjoin ℚ ((constantField l:Set (U u))∪{variableAt u a}) := by
    rw [adjoinSet,restrictScalars_adjoin]
  rw [z] at ht
  apply SigmaSharp.adjoin_values (z ▸ le_acl ((constantField l).adjoinSet {variableAt u a})) _ ht
  rintro w (k|rfl)
  · rw [h.fix w k];exact zero_mem _
  change P (N u a)∈_
  rw [h.unit];exact one_mem _

lemma constant (h : Direction l a P) (y : Y∈base l a) (e : P Y=0) : Y∈constants l := by
  by_contra v
  have g : Y∉(constantField l).acl := fun t => v (SigmaTables.algebraic (mem_acl.mp t))
  have m : N u a∈SigmaQuota.line (constantField l) Y := by
    rw [SigmaQuota.exchange y g]
    exact SigmaQuota.enters _ _
  exact one_ne_zero (h.unit.symm.trans (SigmaQuota.fixed_line h.fix e m))

lemma chain (h : Direction l a P) (f : Polynomial (constantField l)) :
    P (aeval (N u a) f)=aeval (N u a) (derivative f) := by
  have e := (SigmaPitch.based P h.fix).map_aeval f (N u a)
  change P (aeval (N u a) f)=aeval (N u a) (derivative f) • P (N u a) at e
  rwa [h.unit,smul_eq_mul,mul_one] at e

lemma limit (s : Stock l a) (g : level V (N u a)<1+ε) :
    ∀ᶠ i in u,toll V a i≤ε*rate V i := by
  filter_upwards [(SigmaChestnut.argument s).eventually (gt_mem_nhds g),
    (rate_top l).eventually (eventually_gt_atTop 0)] with i t p
  have e := (div_lt_iff₀ p).mp (show log (a i)/rate V i<1+ε from t)
  unfold toll
  linarith only [e]

lemma barrier (h : Direction l a P) (y : Y∈base l a) (d : P Y≠0)
    (p : 0<ε) (g : level V (N u a)<1+ε) (b : 1≤((k:ℝ)+1)*ε) (z : ℕ) :
    ∀ᶠ i in u,¬SigmaGale.Pays (Y.rep i) (SigmaGale.modAt k z (V i)*(P Y).rep i)
      (4*(ε*rate V i)) := by
  filter_upwards [h.barrier y d p b z,limit h.seed g] with i e t
  rintro ⟨q,c,j,f,r⟩
  exact e ⟨q,c,by linarith only [j,t],f,r⟩

lemma drop (h : Direction l a P) (y : Y∈base l a) (d : P Y≠0)
    (p : 0<ε) (g : level V (N u a)<1+ε)
    (r : ∀ᶠ i in u,den (Y.rep i)≤ε*rate V i) :
    ∀ᶠ i in u,den ((P Y).rep i)≤12*(ε*rate V i) ∧
      height ((P Y).rep i)+rate V i≤height (Y.rep i)+30*(ε*rate V i) := by
  obtain ⟨k,t⟩ := exists_nat_gt (1/ε)
  have b : 1≤((k:ℝ)+1)*ε := by linarith only [(div_lt_iff₀ p).mp t,p]
  have n : Y≠0 := by intro z;apply d;rw [z,map_zero]
  filter_upwards [barrier h y d p g b 0,barrier h y d p g b 1,away n,away d,
    l.eventually (eventually_gt_atTop 0),r] with i u₁ u₂ n₀ d₀ s o
  exact both n₀ d₀ (positive k 0 _) (positive k 1 _)
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)) (close 0 b s) o u₁ u₂

def loss (k : ℕ) : ℝ := 3*((12:ℝ)^(k+1)-1)

lemma loss_step (k : ℕ) : loss (k+1)=12*loss k+33 := by
  unfold loss
  rw [pow_succ (12:ℝ) (k+1)]
  ring

def Bound (u : Ultrafilter ℕ) (V : ℕ → ℕ) (Y : U u) (k : ℕ) (ε : ℝ) :=
  ∀ᶠ i in u,den (Y.rep i)≤ε*rate V i ∧
    height (Y.rep i)+loss k*(ε*rate V i)<((k:ℝ)+1)*rate V i

lemma begin_bound (m : AtMost l k Y) (p : 0<ε) (w : loss k*ε<1) :
    Bound u V Y k ε := by
  let δ := (1-loss k*ε)/2
  have d : 0<δ := by unfold δ;linarith
  filter_upwards [mem_regular.mp m.1 ε p,m.2 δ d,
    (rate_top l).eventually (eventually_gt_atTop 0)] with i v h r
  refine ⟨by rwa [den_eq],?_⟩
  have f := mul_pos d r
  unfold δ at *
  linarith only [h,f]

lemma reduce (h : Direction l a P) (y : Y∈base l a) (d : P Y≠0)
    (p : 0<ε) (g : level V (N u a)<1+ε) (b : Bound u V Y k ε) :
    0< k ∧ Bound u V (P Y) (k-1) (12*ε) := by
  have w := drop h y d p g (b.mono fun _ z => z.1)
  cases k with
  | zero =>
    obtain ⟨i,v,t,r⟩ := (w.and (b.and ((rate_top l).eventually (eventually_gt_atTop 0)))).exists
    have e := t.2
    norm_num [loss] at e
    exfalso
    linarith only [e,v.2,height_nonneg ((P Y).rep i),mul_pos p r]
  | succ k =>
    refine ⟨Nat.succ_pos _,?_⟩
    filter_upwards [w,b,(rate_top l).eventually (eventually_gt_atTop 0)] with i v t r
    refine ⟨by rw [mul_assoc];exact v.1,?_⟩
    have e := t.2
    rw [loss_step,Nat.cast_succ] at e
    rw [Nat.succ_sub_one]
    linarith only [e,v.2,mul_pos p r]

theorem polynomial_of_bound (h : Direction l a P) (y : Y∈base l a)
    (p : 0<ε) (g : level V (N u a)<1+ε) (m : Bound u V Y k ε) :
    ∃ f : Polynomial (constantField l),f.natDegree≤ k ∧ aeval (N u a) f=Y := by
  induction k using Nat.strong_induction_on generalizing Y ε with
  | h k ih =>
    by_cases d : P Y=0
    · exact ⟨C (⟨_,constant h y d⟩ : constantField l),by simp,by rw [aeval_C];rfl⟩
    obtain ⟨e,v⟩ := reduce h y d p g m
    obtain ⟨f,b,j⟩ := ih (k-1) (by omega) (closed h y)
      (show 0<12*ε by positivity) (by linarith only [p,g]) v
    obtain ⟨F,r⟩ := primitive f
    have t : Y-aeval (N u a) F∈constantField l :=
      constant h (sub_mem y (evaluates l a F)) (by rw [map_sub,chain h,r,j,sub_self])
    refine ⟨C (⟨_,t⟩ : constantField l)+F,natDegree_add_le .. |>.trans ?_,?_⟩
    · rw [←r,natDegree_derivative] at b
      rw [natDegree_C]
      omega
    rw [map_add,aeval_C]
    exact sub_add_cancel _ _

theorem polynomial (s : Stock l a) (p : 0<ε) (g : level V (N u a)<1+ε)
    (t : 3*((12:ℝ)^(k+1)-1)*ε<1) (h : Y∈base l a) (m : AtMost l k Y) :
    ∃ f : Polynomial (constantField l),f.natDegree≤ k ∧ aeval (N u a) f=Y := by
  obtain ⟨P,w⟩ := SigmaWalnut.direction_exists s
  exact polynomial_of_bound w h p g (begin_bound m p t)

theorem six (s : Stock l a) (g : level V (N u a)<1+(1:ℝ)/200000000)
    (h : Y∈base l a) (m : AtMost l 6 Y) :
    ∃ f : Polynomial (constantField l),f.natDegree≤ 6 ∧ aeval (N u a) f=Y :=
  polynomial s (by norm_num : (0:ℝ)<1/200000000) g (by norm_num) h m

theorem represent (s : Stock l a) (g : level V (N u a)<1+(1:ℝ)/1000000000000)
    (h : Y∈base l a) (m : AtMost l 6 Y) :
    ∃ f : Polynomial (constantField l),aeval (N u a) f=Y := by
  obtain ⟨f,_,e⟩ := six s (g.trans (by norm_num)) h m
  exact ⟨f,e⟩

#print axioms closed
#print axioms constant
#print axioms chain
#print axioms limit
#print axioms barrier
#print axioms drop
#print axioms loss_step
#print axioms begin_bound
#print axioms reduce
#print axioms polynomial_of_bound
#print axioms polynomial
#print axioms six
#print axioms represent

end
end SigmaBank
