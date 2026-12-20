import SigmaBeaconExclude
import SigmaSpinTicket

/-! A lower bound on each of three separate prime observations suffices at every fixed rational direction. -/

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

def Large (s : ℚ) (p q r : ℕ) :=
  (Ready s p ∧ Ready s q ∧ Ready s r) ∧ (p≠q ∧ p≠r ∧ q≠r) ∧ Size s p q r

lemma large (s : ℚ) (a₀ : Tendsto a u atTop) (q₀ : Tendsto q u atTop)
    (r₀ : Tendsto r u atTop) (k : ∀ᶠ i in u,(a i).Prime)
    (m : ∀ᶠ i in u,(q i).Prime) (n : ∀ᶠ i in u,(r i).Prime)
    (d : ∀ᶠ i in u,a i≠q i ∧ a i≠r i ∧ q i≠r i) :
    ∀ᶠ i in u,Large s (a i) (q i) (r i) := by
  have v := eventually_gt_atTop (SigmaBeacon.limit s)
  have g : ∀ᶠ i in u,(threshold (s:ℂ)*1)^3 < (a i:ℝ) :=
    (tendsto_natCast_atTop_atTop.comp a₀).eventually (eventually_gt_atTop _)
  filter_upwards [a₀.eventually v,q₀.eventually v,r₀.eventually v,k,m,n,d,g] with i f e l b c h j o
  refine ⟨⟨⟨b,f⟩,⟨c,e⟩,⟨h,l⟩⟩,j,?_⟩
  rw [Size,SigmaContact.source,norm_mul,norm_pow,norm_mul,Complex.norm_natCast,
    Complex.norm_natCast,Complex.norm_natCast]
  exact o.trans_le (le_mul_of_one_le_right (by positivity) (one_le_pow₀
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast c.one_lt.le)
      (by exact_mod_cast h.one_lt.le))))

variable {A Q T : World u}

theorem impossible (h : ∀ᶠ i in u,Large s (a i) (q i) (r i))
    (e : s≠0) (l : 1+s≠0)
    (t : Target s (whole u a) (whole u q) (whole u r) A Q T) : False := by
  obtain ⟨x,rfl⟩ := mk_surjective A
  obtain ⟨y,rfl⟩ := mk_surjective Q
  obtain ⟨z,rfl⟩ := mk_surjective T
  obtain ⟨_,⟨g,k,f⟩,⟨a₁,a₂,a₃,i,d,j⟩⟩ :=
    (h.and (send (x:=x) (y:=y) (z:=z) t)).exists
  exact SigmaBeacon.exclude ⟨g,k,⟨e,l⟩,i,sub_eq_zero.mp d,sub_eq_zero.mp j⟩ f a₁ a₂ a₃

#print axioms large
#print axioms impossible
end
end SigmaBeam
