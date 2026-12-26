import SigmaFrithAll

/-! Square divisibility for a broad argument of growth exponent strictly
less than two. The extra height of the argument costs strictly less than
the logarithm of either squared prime. -/

namespace SigmaCreek
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog
open scoped Classical Topology
open SigmaVojta
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open Real (log)
open SigmaVolumeTest SigmaSum
open IntermediateField
open SigmaGenericPair (variableAt)
open SigmaTables (constantField plain)
open SigmaLookup (rate rate_top Small)
open SigmaDune (base)
open SigmaWalnut (Stock Direction toll)
open SigmaChestnut (level)
open SigmaRank (ld)
open Polynomial
open SigmaPlace (place nat_place prime_nz)
open SigmaSpin (Vanishes)
open SigmaGale (cheap modAt positive sale evaluates table coprime local_eval fall_two rigidity)
open SigmaBracketBound (baseField)
variable {u : Ultrafilter ℕ} {V a q r b : ℕ → ℕ} {l : Tendsto V u atTop}
variable {P : Derivation ℚ (U u) (U u)} {X : U u}

lemma margin (s : Stock l a) (h : level V (N u a)<2) :
    ∃ ε : ℝ,0<ε ∧ ∀ᶠ i in u,toll V a i+3*(ε*rate V i)≤ rate V i := by
  let ε := (2-level V (N u a))/4
  have m : level V (N u a)<2-3*ε := by unfold ε;linarith
  refine ⟨ε,by unfold ε;linarith,?_⟩
  filter_upwards [(SigmaChestnut.argument s).eventually (gt_mem_nhds m),
    (rate_top l).eventually (eventually_gt_atTop 0)] with i t p
  have e := (div_lt_iff₀ p).mp (show log (a i)/rate V i<2-3*ε from t)
  unfold toll
  linarith only [e]

theorem square (h : Direction l a P) (k : level V (N u a)<2) (p : ∀ᶠ i in u,(q i).Prime)
    (t : ∀ᶠ i in u,0< b i) (v : ∀ᶠ i in u,V i≤ q i)
    (y : X∈base l a) (e : X=N u b*N u q^2) : Vanishes u q (P X) := by
  by_contra n
  have d : P X≠0 := by
    intro w
    apply n
    rw [w,Vanishes,zero_div]
    exact zero_mem _
  have j : ld P X∉place u q := by
    intro o
    have g : X/N u q∈place u q := by
      rw [e,sq,←mul_assoc,mul_div_cancel_right₀ _ (show N u q≠0 from prime_nz p)]
      exact mul_mem (nat_place ..) (nat_place ..)
    have z : X≠0 := by intro r;apply d;rw [r,map_zero]
    apply n
    have f := mul_mem o g
    rwa [ld,←mul_div_assoc,div_mul_cancel₀ _ z] at f
  have f : SigmaPitch.Pays u q X (ld P X) := by
    subst X
    exact SigmaPitch.regular_price p t n j
  obtain ⟨ε,w,c⟩ := margin h.seed k
  obtain ⟨L,z⟩ := exists_nat_gt (1/ε)
  have d₀ : 1≤((L:ℝ)+1)*ε := by linarith only [(div_lt_iff₀ w).mp z,w]
  have g := h.barrier y d w d₀ 0
  have m : ∀ᶠ i in u,0< modAt L 0 (V i) ∧ modAt L 0 (V i)< q i :=
    ((l.eventually (cheap L 0).thin).and v).mono fun _ e => ⟨positive ..,e.1.trans_le e.2⟩
  have u₀ : ∀ᶠ i in u,4*(1/4*rate V i)≤ log (q i:ℝ) := by
    filter_upwards [v,l.eventually (eventually_gt_atTop 0)] with i j b
    unfold rate
    linarith only [log_le_nat b j]
  obtain ⟨i,r,s,t₀,C,h₀,m₀,e₀⟩ := (g.and (c.and (sale p m f u₀))).exists
  exact r ⟨t₀,C,by linarith only [s,h₀],m₀,e₀⟩

lemma chain (h : Direction l a P) (f : Polynomial (constantField l)) :
    P (aeval (N u a) f)=aeval (N u a) (derivative f) := by
  have e := (SigmaPitch.based P h.fix).map_aeval f (N u a)
  change P (aeval (N u a) f)=aeval (N u a) (derivative f) • P (N u a) at e
  rwa [h.unit,smul_eq_mul,mul_one] at e

lemma repeated (h : Direction l a P) (p : ∀ᶠ i in u,(q i).Prime) (j : ¬Small u V plain q)
    {f g : Polynomial (constantField l)} (c : IsCoprime g (derivative g))
    (v : Vanishes u q (aeval (N u a) (f*g))) (w : Vanishes u q (P (aeval (N u a) (f*g))))
    (n : aeval (N u a) f≠0) : (aeval (N u a) f)⁻¹∉place u q := by
  intro e
  rw [map_mul] at v
  have t := SigmaSpin.vanish_mul v e
  rw [mul_right_comm,mul_inv_cancel₀ n,one_mul] at t
  apply coprime p j c t
  rw [map_mul,Derivation.leibniz,chain h,chain h,smul_eq_mul,smul_eq_mul] at w
  have d := SigmaSpin.vanish_mul t (local_eval p j a (derivative f))
  have o := sub_mem w d
  rw [←sub_div,add_sub_cancel_right] at o
  have u₀ := SigmaSpin.vanish_mul o e
  rwa [mul_right_comm,mul_inv_cancel₀ n,one_mul] at u₀

theorem factor (h : Direction l a P) (k : level V (N u a)<2) (p : ∀ᶠ i in u,(q i).Prime)
    (j : ¬Small u V plain q) (s : ∀ᶠ i in u,0< b i) (t : ∀ᶠ i in u,V i≤ q i)
    {f g : Polynomial (constantField l)} (c : IsCoprime g (derivative g))
    (e : aeval (N u a) (f^2*g)=N u b*N u q^2) : (aeval (N u a) f)⁻¹∉place u q := by
  have v : Vanishes u q (aeval (N u a) (f^2*g)) := by
    rw [e,Vanishes,sq,←mul_assoc,mul_div_cancel_right₀ _ (show N u q≠0 from prime_nz p)]
    exact mul_mem (nat_place ..) (nat_place ..)
  have w := square h k p s t (evaluates l a _) e
  have n : aeval (N u a) (f^2)≠0 := by
    rw [map_mul] at e
    exact left_ne_zero_of_mul (e.trans_ne (mul_ne_zero
      (mk_ne_zero.mpr (s.mono fun _ x => Nat.cast_ne_zero.mpr x.ne')) (pow_ne_zero _ (prime_nz p))))
  have z := repeated h p j c v w n
  rw [map_pow,←inv_pow] at z
  exact fun e => z (pow_mem e 2)

theorem capture (s : Stock l a) (u₁ : level V (N u a)<2) (p : ∀ᶠ i in u,(q i).Prime) (p' : ∀ᶠ i in u,(r i).Prime)
    (dis : ∀ᶠ i in u,q i≠r i) (j : ¬Small u V plain q) (j' : ¬Small u V plain r)
    (t : ∀ᶠ i in u,V i≤ q i) (t' : ∀ᶠ i in u,V i≤ r i) (p₀ : ∀ᶠ i in u,(b i).Prime)
    (f : Polynomial (constantField l)) (e : aeval (N u a) f=N u b*(N u q*N u r)^2) :
    N u b∈base l a := by
  obtain ⟨P,h⟩ := SigmaWalnut.direction_exists s
  obtain ⟨d,g,k,w⟩ := exists_sq_mul_squarefree f
  rw [←k] at e
  have c : IsCoprime g (derivative g) := PerfectField.separable_iff_squarefree.mpr w
  have v := factor h u₁ (f:=d) (b:=fun i => b i*r i^2) p j
    ((p₀.and p').mono fun _ z => Nat.mul_pos z.1.pos (pow_pos z.2.pos _)) t c
    (by rw [e,N_mul,SigmaWake.N_pow];ring)
  have v' := factor h u₁ (f:=d) (b:=fun i => b i*q i^2) p' j'
    ((p₀.and p).mono fun _ z => Nat.mul_pos z.1.pos (pow_pos z.2.pos _)) t' c
    (by rw [e,N_mul,SigmaWake.N_pow];ring)
  have u₀ := fall_two p p' dis v v' (table l a d)
  rw [map_mul,map_pow] at e
  have y : aeval (N u a) g*(aeval (N u a) d/(N u q*N u r))^2=N u b := by
    rw [div_pow,←mul_div_assoc,mul_comm (aeval _ g),e,mul_div_cancel_right₀ _
      (pow_ne_zero 2 (show N u q*N u r≠0 from mul_ne_zero (prime_nz p) (prime_nz p')))]
  have x := rigidity (table l a g) u₀ p₀ y
  rw [←y]
  exact mul_mem (evaluates l a g) (pow_mem (SigmaQuota.lower (constantField l) (variableAt u a) x) _)

theorem capture_base (s : Stock l a) (u₁ : level V (N u a)<2) (p : ∀ᶠ i in u,(q i).Prime) (p' : ∀ᶠ i in u,(r i).Prime)
    (dis : ∀ᶠ i in u,q i≠r i) (j : ¬Small u V plain q) (j' : ¬Small u V plain r)
    (t : ∀ᶠ i in u,V i≤ q i) (t' : ∀ᶠ i in u,V i≤ r i) (p₀ : ∀ᶠ i in u,(b i).Prime)
    (f : Polynomial (baseField l)) (e : aeval (N u a) f=N u b*(N u q*N u r)^2) :
    N u b∈base l a := by
  have w : baseField l ≤ constantField l := SigmaTables.initial l
  refine capture s u₁ p p' dis j j' t t' p₀ (f.map (inclusion w).toRingHom) ?_
  rw [aeval_def,eval₂_map]
  exact e

#print axioms margin
#print axioms square
#print axioms chain
#print axioms repeated
#print axioms factor
#print axioms capture
#print axioms capture_base

end
end SigmaCreek
