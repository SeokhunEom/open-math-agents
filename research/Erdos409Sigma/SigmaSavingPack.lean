import SigmaSavingTotal

/-! A row has strict margin when the initial state has smaller power scale than the level times all the primes in its path. -/

namespace SigmaSaving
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
open SigmaUltralog (N Z N_add N_mul)
open SigmaRank (nextVal Run)
variable {u : Ultrafilter ℕ} {A I R : Type} {m : ℕ}
variable {M D Q B : ℕ} {c : Fin m → ℕ} {q a : I → ℕ → ℕ}

def Margin (m D M : ℕ) (q a : ℕ → ℕ) : Prop :=
  Run m M q a ∧ (initial q a)^D * M ≤ (M*q 0*∏ j : Fin m,q (j.val+1))^D

def linear (B : ℕ) (c : Fin m → ℕ) (q a : ℕ → ℕ) :=
  B+initial q a+∑ j,c j*q j

structure Pack (D M Q B : ℕ) (c : Fin m → ℕ) (q a : I → ℕ → ℕ) : Prop where
  pos : 0 < Q
  le : Q ≤ M
  large : M^(2*D) ≤ Q^(2*D+1)
  intercept : B < Q
  coef : ∀ i,c i < Q
  row : ∀ i,Margin m D M (q i) (a i)
  div : ∀ i,Q ∣ linear B c (q i) (a i)

abbrev quotient (Q B : ℕ) (c : Fin m → ℕ) (q a : ℕ → ℕ) := linear B c q a / Q

lemma Pack.eq (p : Pack D M Q B c q a) (i : I) :
    Q * quotient Q B c (q i) (a i) = linear B c (q i) (a i) :=
  Nat.mul_div_cancel' (p.div i)

lemma Pack.qpos (p : Pack D M Q B c q a) (i : I) :
    0 < quotient Q B c (q i) (a i) := by
  have h : 0 < initial (q i) (a i) := (p.row i).1.first
  have e := p.eq i
  by_contra! w
  rw [Nat.eq_zero_of_le_zero w,mul_zero,linear] at e
  omega

lemma Pack.box (p : Pack D M Q B c q a) (s : A → ℕ) (sp : ∀ i,0 < s i) :
    Box M Q s (fun i => initial (q i) (a i)) (fun i => q i 0)
      (fun i => quotient Q B c (q i) (a i))
      (fun j : Steps I m => q (ofLex j).1 (ofLex j).2)
      (fun j => a (ofLex j).1 (ofLex j).2)
      (fun j => q (ofLex j).1 ((ofLex j).2.val+1))
      (fun j => a (ofLex j).1 ((ofLex j).2.val+1)) :=
  ⟨p.pos,p.le,sp,fun i => (p.row i).1.init.px,fun i => (p.row i).1.init.low,
    fun i => ⟨_,(p.row i).1.init.ap,rfl⟩,p.qpos,
    fun j => (p.row (ofLex j).1).1.row _ (ofLex j).2.isLt⟩

lemma Pack.gain (p : Pack D M Q B c q a) (i : I) :
    log (M:ℝ) ≤ (2*(D:ℝ))*(log (Q:ℝ)+log (q i 0:ℝ)-log (initial (q i) (a i):ℝ)+
      ∑ j : Fin m, log (q i (j.val+1):ℝ)) := by
  obtain ⟨r,w⟩ := p.row i
  exact SigmaSaving.gain (y:=fun j : Fin m => q i (j.val+1)) p.pos p.le r.first r.init.xp
    (fun j => (r.row j j.isLt).yp) p.large w

#print axioms Pack.eq
#print axioms Pack.qpos
#print axioms Pack.box
#print axioms Pack.gain
end
end SigmaSaving
