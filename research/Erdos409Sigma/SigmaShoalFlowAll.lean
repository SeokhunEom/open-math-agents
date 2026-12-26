import SigmaSwellAll
import SigmaHeadlandAll

/-! For an argument of level below three halves choose enough consecutive
multipliers to force vanishing of an iterated derivative. The cost of the
factorial attached to the number of multipliers is fixed as V grows. -/

namespace SigmaShoalFlow
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical Topology
open SigmaVojta
open Real (log)
open SigmaVolumeTest (away)
open SigmaTables (constantField)
open SigmaLookup (rate rate_top)
open SigmaDune (base)
open SigmaWalnut (Stock Direction toll)
open SigmaChestnut (level)
open SigmaGale (positive close modAt)
open SigmaHeadland (stable integrate)
open Polynomial
variable {u : Ultrafilter ℕ} {V a x : ℕ → ℕ} {l : Tendsto V u atTop}
variable {P : Derivation ℚ (U u) (U u)} {d : ℕ}

lemma choose (ξ : ℝ) (g : ξ<3/2) (d : ℕ) :
    ∃ (n : ℕ) (ε : ℝ) (k : ℕ),0<n ∧ 0<ε ∧ 1≤((k:ℝ)+1)*ε ∧
      (n:ℝ)*d+2*(k:ℝ)*(((n:ℝ)+1)*(ξ-1+4*ε)+n*ε)<(n:ℝ)*k*(1-ε) := by
  have w : 0<3-2*ξ := by linarith only [g]
  obtain ⟨n,j⟩ := exists_nat_gt (1/(3-2*ξ))
  have z : 0<(n:ℝ) := lt_trans (by positivity) j
  have t : 0<(n:ℝ)-2*(n+1)*(ξ-1) := by linarith only [(div_lt_iff₀ w).mp j,g]
  let ε := ((n:ℝ)-2*(n+1)*(ξ-1))/(8*(n+1)+3*n+1)
  have p : 0<ε := by unfold ε; positivity
  obtain ⟨k,r⟩ := exists_nat_gt (((n:ℝ)*d+1)/ε)
  have h := (div_lt_iff₀ p).mp r
  refine ⟨n,ε,k,by exact_mod_cast z,p,?_,?_⟩
  · linarith only [h,p,show 0≤(n:ℝ)*d by positivity]
  have q : (8*((n:ℝ)+1)+3*n+1)*ε=(n:ℝ)-2*(n+1)*(ξ-1) :=
    mul_div_cancel₀ _ (by positivity)
  have f := congrArg (fun x : ℝ => (k:ℝ)*x) q
  linarith only [f,h]

lemma budget (s : Stock l a) (g : level V (N u a)<3/2)
    (m : ∀ᶠ i in u,0< x i ∧ x i≤ V i^d) :
    ∃ (n : ℕ) (ε : ℝ) (k : ℕ),0<n ∧ 0<ε ∧ 1≤((k:ℝ)+1)*ε ∧
      ∀ᶠ i in u,(n:ℝ)*log (x i)+2*(k:ℝ)*(((n:ℝ)+1)*(toll V a i+3*(ε*rate V i))+
        n*log (n.factorial:ℝ)) < (n:ℝ)*k*log (modAt k 0 (V i)) := by
  obtain ⟨n,ε,k,r,p,b,f⟩ := choose _ g d
  let δ := level V (N u a)-1+ε
  have g₀ : level V (N u a)<1+δ := by unfold δ;linarith only [p]
  refine ⟨n,ε,k,r,p,b,?_⟩
  filter_upwards [m,SigmaBank.limit s g₀,l.eventually (eventually_gt_atTop 0),
    (rate_top l).eventually (eventually_gt_atTop 0),
    (rate_top l).eventually (eventually_ge_atTop (log (n.factorial:ℝ)/ε))] with i v t z y u₀
  have h := log_le_nat v.1 v.2
  rw [Nat.cast_pow,Real.log_pow] at h
  have h₀ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)
  have j := mul_le_mul_of_nonneg_left (close 0 b z) (show (0:ℝ)≤ n*(k:ℝ) by positivity)
  have k₀ := mul_le_mul_of_nonneg_left t (show (0:ℝ)≤ 2*(k:ℝ)*((n:ℝ)+1) by positivity)
  have k₁ := mul_le_mul_of_nonneg_left ((div_le_iff₀ p).mp u₀)
    (show (0:ℝ)≤ 2*(k:ℝ)*n by positivity)
  have f₀ := mul_lt_mul_of_pos_right f y
  unfold δ at k₀
  unfold rate at k₀ k₁ f₀ ⊢
  linarith only [h₀,j,k₀,k₁,f₀]

lemma vanish (h : Direction l a P) (g : level V (N u a)<3/2) (z : N u x∈base l a)
    (m : ∀ᶠ i in u,0< x i ∧ x i≤ V i^d) : ∃ j : ℕ,P^[j] (N u x)=0 := by
  by_contra! v
  obtain ⟨n,ε,k,r,p,b,t⟩ := budget h.seed g m
  let Y : ℕ → U u := fun j => P^[j] (N u x)
  have shift (j : ℕ) : Y (j+1)=P (Y j) := Function.iterate_succ_apply' ..
  have y (j : Fin k) : Y j.val∈base l a := stable h z _
  have d₀ (j : Fin k) : P (Y j.val)≠0 := by rw [←shift];exact v _
  have e (b₀ : Fin (n+1)) := SigmaStrand.barrier h y d₀ p b b₀.val
  have w : ∀ᶠ i in u,∀ j : Fin (k+1),(Y j.val).rep i≠0 :=
    eventually_all.mpr (fun j => away (show Y j.val≠0 from v _))
  have o : ∀ᶠ i in u,(Y 0).rep i=(x i:ℚ) := eventually_rep_mk _ _
  obtain ⟨i,t₀,w₀,o₀,e₀⟩ := (t.and (w.and (o.and (eventually_all.mpr e)))).exists
  let f j := (Y j).rep i
  have n₀ (j : ℕ) (h : j≤ k) : f j≠0 := w₀ ⟨j,Nat.lt_succ_of_le h⟩
  have j : (n:ℝ)*log (f 0:ℝ)+2*(k:ℝ)*(((n:ℝ)+1)*(toll V a i+3*(ε*rate V i))+
      n*log (n.factorial:ℝ)) < (n:ℝ)*k*log (modAt k 0 (V i)) := by
    rw [show f 0=(x i:ℚ) from o₀,Rat.cast_natCast]
    exact t₀
  obtain ⟨j,hj,q⟩ := SigmaSwell.many_mul (y:=f) (a:=x i) o₀ n₀ (positive k 0 (V i)) r j
  have eq : modAt k 0 (V i)+j=modAt k j (V i) := by unfold modAt;omega
  rw [eq] at q
  simp only [f,shift] at q
  exact e₀ ⟨j,Nat.lt_succ_of_le hj⟩ q

theorem represent_of (s : Stock l a) (g : level V (N u a)<3/2)
    (h : N u x∈base l a) (m : ∀ᶠ i in u,0< x i ∧ x i≤ V i^d) :
    ∃ f : Polynomial (constantField l),aeval (N u a) f=N u x := by
  obtain ⟨P,r⟩ := SigmaWalnut.direction_exists s
  obtain ⟨_,v⟩ := vanish r g h m
  exact integrate r h v

theorem represent (s : Stock l a) (g : level V (N u a)<3/2)
    (h : N u x∈base l a) (m : ∀ᶠ i in u,0< x i ∧ x i≤ V i^7) :
    ∃ f : Polynomial (constantField l),aeval (N u a) f=N u x :=
  represent_of s g h m

#print axioms choose
#print axioms budget
#print axioms vanish
#print axioms represent_of
#print axioms represent

end
end SigmaShoalFlow
