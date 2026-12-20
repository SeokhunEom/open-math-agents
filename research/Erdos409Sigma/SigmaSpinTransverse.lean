import SigmaSpinMonomials

/-! A zero with nonvanishing derivative exists within the small span of input monomials. -/

namespace SigmaSpin
noncomputable section
open SigmaContact Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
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
variable (h : Sample u D s a q r y)

include h

lemma Sample.stable (m : x∈room u a q r) : D x∈room u a q r :=
  (flow D).stable (a:=N u a) (q:=N u q) (r:=N u r) (s:=s) (d:=2)
    (b:=1) (c:=-2*(1+s)) h.ca (by change D (N u q)=_; rw [one_smul,h.cq]) h.cr m

theorem Sample.transverse (l : Tendsto y u atTop)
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

#print axioms Sample.stable
#print axioms Sample.transverse
end
end SigmaSpin
