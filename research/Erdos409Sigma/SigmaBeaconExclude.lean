import SigmaBeaconCoordinates
import SigmaBeaconConjugate
import SigmaBeaconLift

/-! No critical point preserves the three weighted relations once the distinct primes exceed a cutoff depending only on the slope. -/

namespace SigmaBeacon
noncomputable section
open SigmaSpin SigmaContact
open scoped Classical
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
variable {a b c x y z A Q R : ℂ} {s : ℚ} {p q r L i j : ℕ}
variable {K : Type} [Field K] (ι ψ : K →+* ℂ)
variable {u w o m n : K}

lemma contradiction_over [NumberField K] (t : Point s p q r (ι u) (ι w) (ι o))
    (h : Size s p q r) (k : Chosen (ι u/p) (ι w/q) (ι o/r) x y)
    (g : Same x y) (a : IsIntegral ℤ x) (b : x≠0) : False := by
  obtain ⟨m,n,f,rfl,rfl⟩ := choose_lifts ι k
  obtain ⟨σ,d⟩ := large_conjugate ι a b
  exact d.not_gt (all_inside ι σ t h f g)

theorem exclude (t : Point s p q r A Q R) (h : Size s p q r)
    (u : Linked L p q A Q) (w : Linked L p r A R) (o : Linked L q r Q R) : False := by
  obtain ⟨x,y,k,g⟩ := select t h u w o
  obtain ⟨a,b,c,d,e⟩ := coordinates t k g
  obtain ⟨F,m,n,j,fin⟩ := finite_field c d e
  let : NumberField F := .mk
  exact contradiction_over F.val.toRingHom (u:=⟨A,m⟩) (w:=⟨Q,n⟩) (o:=⟨R,j⟩) t h k g a b

#print axioms contradiction_over
#print axioms exclude
end
end SigmaBeacon
