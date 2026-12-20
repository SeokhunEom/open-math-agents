import SigmaBeamConstants

/-! Use a transverse zero and a fixed zero to bound the income from the target prime. -/

namespace SigmaBeam
noncomputable section
open SigmaSpin SigmaContact Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog SigmaVojta
open scoped Classical
open SigmaPlace
open SigmaGenericPair (variableAt)
open SigmaLookup (rate rate_top)
open SigmaLocalization (weight drop weigh valuation)
open Real (log)
variable {u : Ultrafilter ℕ} {s : ℚ} {V a q r y b : ℕ → ℕ}
variable {x z w : U u} {m n : ℕ} {P : Subfield (U u)} {D : Derivation ℚ (U u) (U u)}
open SigmaBeacon (Ready Size)
open SigmaRank (ld ld_pow ld_div)
variable (h : Observation u D s a q r y)

include h

lemma Observation.stable (m : x∈room u a q r) : D x∈room u a q r :=
  (flow D).stable (a:=N u a) (q:=N u q) (r:=N u r) (s:=s) (d:=2)
    (b:=1) (c:=-2*(1+s)) h.ca (by change D (N u q)=_; rw [one_smul,h.cq]) h.cr m

theorem Observation.transverse (l : Tendsto y u atTop)
    (m : Vanishes u y (output (N u a) (N u q) (N u r))) :
    ∃ x∈room u a q r,Vanishes u y x ∧ ¬Vanishes u y (D x) := by
  by_contra! f
  let B := kernel u y h.py l (room u a q r)
  have g : ∀ w,B.mkQ w=0 → B.mkQ (D w)=0 := by
    intro z v
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at v ⊢
    exact ⟨h.stable v.1,f z v.1 v.2⟩
  have z : B.mkQ (output (N u a) (N u q) (N u r))=0 := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨starting u a q r,m⟩
  exact unstable (u:=B.mkQ) (D:=D) (x:=N u a) (y:=N u q) (z:=N u r)
    (s:=s) (flow D) h.ca h.cq h.cr z g h.nonzero h.valid h.alive (power_test h.py l a q r)

theorem Observation.critical (l : Tendsto y u atTop) (i : input u a q r⊆P)
    (bound : P≤ small (rate_top l))
    (m : Vanishes u y (output (N u a) (N u q) (N u r)))
    (v : Vanishes u y (D (output (N u a) (N u q) (N u r)))) :
    ∃ w∈P, invertible u y w ∧ ld D w∉place u y := by
  obtain ⟨z,s,k,d,t⟩ := h.fixed l i m v
  obtain ⟨x,b,g,e⟩ := h.transverse l m
  have a₀ : x≠0 := by
    rintro rfl
    apply e
    unfold Vanishes
    rw [map_zero,zero_div]
    exact zero_mem _
  have w := within i b
  obtain ⟨m,n,p,r⟩ := paired h.py l a₀ k g t (bound w) (bound s)
  exact ⟨x^m/z^n,P.div_mem (P.pow_mem w _) (P.pow_mem s _),r,pole h.py l p a₀ k g e d⟩

theorem Observation.ticket (l : Tendsto y u atTop) (i : input u a q r⊆P)
    (bound : P≤ small (rate_top l))
    (m : output (N u a) (N u q) (N u r)=N u b*N u y^2) :
    ld D (N u b*N u y^2)∉place u y ∧ ¬Vanishes u y (D (N u b*N u y^2)) ∨
    ∃ w∈P, invertible u y w ∧ ld D w∉place u y := by
  have n : N u y≠0 := prime_nz h.py
  have v : Vanishes u y (N u b*N u y^2) := by
    unfold Vanishes
    rw [pow_two,←mul_assoc,mul_div_cancel_right₀ _ n]
    exact mul_mem (nat_place ..) (nat_place ..)
  by_cases e : Vanishes u y (D (N u b*N u y^2))
  · rw [←m] at e v
    exact .inr (h.critical l i bound v e)
  left
  refine ⟨?_,e⟩
  have k : N u b*N u y^2≠0 := by
    intro g
    rw [g,map_zero] at e
    exact e (by unfold Vanishes;rw [zero_div];exact zero_mem _)
  intro g
  have z := mul_mem g (show N u b*N u y^2/N u y∈place u y from v)
  rw [ld,←mul_div_assoc,div_mul_cancel₀ _ k] at z
  exact e z

#print axioms Observation.stable
#print axioms Observation.transverse
#print axioms Observation.critical
#print axioms Observation.ticket
end
end SigmaBeam
