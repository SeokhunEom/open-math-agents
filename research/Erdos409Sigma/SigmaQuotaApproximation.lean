import SigmaQuotaGrid

/-! Simultaneously choose a generator and a row covering its height up to an arbitrary error. -/

namespace SigmaQuota
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta hiding ratio
open scoped Classical
open ArithmeticJacobian
open SigmaUltralog hiding source
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
open SigmaContact (source output G)
open SigmaIncline (Admits Mode local_price lift_options point ratio Split earn)
open SigmaPitch (enlarge Pays)
open SigmaEcho (Response Low Control Data Motion)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w s : U u} {H E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}

def Replaces (E : IntermediateField ℚ (U u)) (q r : ℕ → ℕ) (x : U u) :=
  x≠0 ∧ x∉E.acl ∧ line E x=line E (N u q) ∧
    ∃ m n : ℤ,m.natAbs≤216 ∧ n.natAbs≤216 ∧ (m≠0 ∨ n≠0) ∧
      monomial (N u q) (N u r) m n/x∈E.acl

def Invoice (M : ℕ → ℕ) (C δ : ℝ) (D : Derivation ℚ (U u) (U u)) (f : Slot → U u)
    (x : U u) :=
  ∀ᶠ i in u,∃ t,Admits f (fun j => ld D (f j)) i t ∧ height (x.rep i)≤ C*(t+δ*rate M i)

theorem invoice (h : Row (line E (N u q)) D a q r) (f : ∀ t∈E,D t=0)
    (g : Window u M a q r y b) (l : Tendsto M u atTop)
    (j : Uniform u M C) (n : N u r∉E.acl) (k : N u a∉E.acl)
    (c : 2≤ C) {δ : ℝ} (d : 0<δ) :
    ∃ x : U u,Replaces E q r x ∧ ∃ w : Slot → U u,(∀ i,w i∈line E (N u q)) ∧
      (∀ i,w i≠0) ∧ (∀ i,ld D (w i)≠0) ∧ Invoice M C δ D w x := by
  have b₀ : ∀ ε,0<ε → ε<1 → Earns M (line E (N u q)) D ε ∨ NewAxis M E q r C ε :=
    fun _ p e => (result h f g l j p e n k).imp_left Wins.earns
  obtain ⟨t,_,⟨w,p,y₀,z,o⟩,m,n,v,r,b₀,x,ex,tx,gx,wx,bx⟩ :=
    grid (h.zero M) (fun _ e => h.ceiling f g c e) b₀ d
  refine ⟨x,⟨ex,tx,gx,m,n,v,r,b₀,wx⟩,w,p,y₀,z,?_⟩
  filter_upwards [o,bx] with i hi t₀
  obtain ⟨s,t₁,ht⟩ := hi
  rw [add_mul] at t₀
  exact ⟨s,ht,t₀.trans (mul_le_mul_of_nonneg_left (add_le_add_left t₁ _)
    ((by norm_num : (0:ℝ)≤2).trans c))⟩

#print axioms Replaces
#print axioms Invoice
#print axioms invoice
end
end SigmaQuota
