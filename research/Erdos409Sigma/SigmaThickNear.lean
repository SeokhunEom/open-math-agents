import SigmaThickRun

/-! Within one tenth of the scale, products stay within a factor two of the starting value. -/

namespace SigmaThick
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (exps expansion witness)
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaPlace (region Window)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
variable (t : Track d e u N) (v : ℤ)
open SigmaLocalization (fractions)
open SigmaPlace (place)
open SigmaTables (ringAt)
open SigmaControlled (Route)
open SigmaLocalization (chart chart_mem)
open SigmaPackBox (Low Fit)

lemma single_step {N a q b r : ℕ} (s : SigmaThreeMin.Step N q a r b) :
    a*q^2 ≤ b*r^2 ∧ N*(b*r^2) ≤ (N+5)*(a*q^2) := by
  have h : b*r^2+1=(a+1)*(q^2+q+1) := s.eq
  have x := s.src.la.le
  have y := s.src.lq.le
  have z := s.src.qp.pos
  constructor
  · nlinarith only [h,Nat.zero_le (a*q),Nat.zero_le a,Nat.zero_le (q^2),Nat.zero_le q]
  have p : N*(a*q) ≤ a*q^2 := by nlinarith only [Nat.mul_le_mul_left (a*q) y]
  have t : N*a ≤ a*q^2 := by nlinarith only [p,Nat.mul_le_mul_left (N*a) (show 1 ≤ q from z)]
  have m : N*q^2 ≤ a*q^2 := Nat.mul_le_mul_right _ x
  have d : N*q ≤ a*q^2 := (Nat.mul_le_mul_left N (Nat.le_self_pow (by decide : 2≠0) q)).trans m
  nlinarith only [congrArg (N * ·) h,p,t,m,d,Nat.zero_le (a*q^2)]

lemma near {N : ℕ} (h : 0 < N) (c : Chain N k a q) (e : 10*k ≤ N) :
    a 0*q 0^2 ≤ a k*q k^2 ∧ a k*q k^2 ≤ 2*(a 0*q 0^2) := by
  let X (j : ℕ) := a j*q j^2
  have z : ∀ j ≤ k,X 0 ≤ X j ∧ N*X j ≤ (N+10*j)*X 0 := by
    intro j w
    induction j with
    | zero => simp
    | succ j ih =>
      have d : SigmaThreeMin.Step N (q j) (a j) (q (j+1)) (a (j+1)) := by
        obtain ⟨f,g,_,_,_,v,x,p⟩ := c.1 j (by omega)
        obtain ⟨b,i,_,_,_,y,z,l⟩ := c.1 (j+1) w
        exact ⟨⟨g,f,x,v,p⟩,⟨i,b,z,y,l⟩,c.2 j w⟩
      obtain ⟨i,r⟩ := ih (by omega)
      obtain ⟨m,t⟩ : X j ≤ X (j+1) ∧ N*X (j+1) ≤ (N+5)*X j := single_step d
      refine ⟨i.trans m,?_⟩
      have u : X j ≤ 2*X 0 := by
        apply Nat.le_of_mul_le_mul_left _ h
        exact r.trans (by rw [←mul_assoc N 2 (X 0)];exact Nat.mul_le_mul_right _ (by omega))
      nlinarith only [r,u,t]
  obtain ⟨i,r⟩ := z k le_rfl
  exact ⟨i,Nat.le_of_mul_le_mul_left (r.trans (by rw [←mul_assoc N 2 (X 0)];exact Nat.mul_le_mul_right _ (by omega))) h⟩

#print axioms single_step
#print axioms near
end
end SigmaThick
