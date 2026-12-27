import SigmaFlintAll

/-! Two polynomial factors and one coefficient in a fixed-power transition.
The exceptional case will be supplied by a separate local argument. -/

namespace SigmaFlint
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVojta SigmaUltralog
open scoped Classical
open SigmaRank (ld ld_pow)
open SigmaPlace (prime_nz place invertible)
open SigmaSpin (Vanishes)
open SigmaLookup (rate rate_top)
open IntermediateField Polynomial
variable {u : Ultrafilter ℕ} {M q a c y b : ℕ → ℕ}
variable {w k : ℕ} {P Q : ℚ[X]}

structure Transition (u : Ultrafilter ℕ) (M : ℕ → ℕ) (w k : ℕ) (P Q : ℚ[X])
    (q a c y b : ℕ → ℕ) : Prop where
  power : 0< k
  dp : 0< P.natDegree
  dq : 0< Q.natDegree
  sp : P.Separable
  sq : Q.Separable
  cp : P.coeff 0≠0
  cq : Q.coeff 0≠0
  cop : ∀ᶠ i in u,0< q i ∧ 0< a i ∧ (q i).Coprime (a i)
  unit : ∀ᶠ i in u,(q i).Coprime k
  cap : ∀ᶠ i in u,M i≤ a i*q i^k ∧ a i*q i^k≤ M i^w ∧ 0< c i ∧ c i≤ M i^w
  py : ∀ᶠ i in u,(y i).Prime
  high : ∀ᶠ i in u,M i≤ y i
  pos : ∀ᶠ i in u,0< b i
  eq : N u c*aeval (N u a) P*aeval (N u q) Q-1=N u b*N u y^2

abbrev Exceptional (u : Ultrafilter ℕ) (k : ℕ) (q a c y b : ℕ → ℕ) :=
  ∀ (H : IntermediateField ℚ (U u)) (D : Derivation ℚ (U u) (U u)),
    N u a∈H → N u q∈H → N u c∈H → D (N u a)=-(k:U u)*N u a →
    D (N u q)=N u q → D (N u c)=0 → Vanishes u y (D (N u b*N u y^2)) →
    ∃ v∈H,invertible u y v ∧ ld D v∉place u y

variable (g : Transition u M w k P Q q a c y b)
include g

lemma Transition.to_top (l : Tendsto M u atTop) : Tendsto y u atTop :=
  tendsto_atTop_mono' _ g.high l

lemma Transition.qnz : N u q≠0 :=
  mk_ne_zero.mpr (g.cop.mono fun _ t => Nat.cast_ne_zero.mpr t.1.ne')

lemma Transition.anz : N u a≠0 :=
  mk_ne_zero.mpr (g.cop.mono fun _ t => Nat.cast_ne_zero.mpr t.2.1.ne')

lemma Transition.cnz : N u c≠0 :=
  mk_ne_zero.mpr (g.cap.mono fun _ t => Nat.cast_ne_zero.mpr t.2.2.1.ne')

lemma Transition.sizes (l : Tendsto M u atTop) :
    N u q∈small (rate_top l) ∧ N u a∈small (rate_top l) ∧ N u c∈small (rate_top l) := by
  refine ⟨SigmaFerry.bounded l (w₀:=w) ?_,SigmaFerry.bounded l (w₀:=w) ?_,
    SigmaFerry.bounded l (w₀:=w) (g.cap.mono fun _ t => t.2.2)⟩
  · filter_upwards [g.cop,g.cap] with i r t
    exact ⟨r.1,(Nat.le_self_pow g.power.ne' _).trans ((Nat.le_mul_of_pos_left _ r.2.1).trans t.2.1)⟩
  filter_upwards [g.cop,g.cap] with i r t
  exact ⟨r.2.1,(Nat.le_mul_of_pos_right _ (pow_pos r.1 _)).trans t.2.1⟩

lemma Transition.large (l : Tendsto M u atTop) : Transcendental ℚ (N u a*N u q^k) := by
  rw [←SigmaWake.N_pow,←N_mul]
  exact SigmaCopies.unbounded l (g.cap.mono fun _ e => e.1)

#print axioms Transition.mk
#print axioms Exceptional
#print axioms Transition.to_top
#print axioms Transition.qnz
#print axioms Transition.anz
#print axioms Transition.cnz
#print axioms Transition.sizes
#print axioms Transition.large

end
end SigmaFlint

