import SigmaBeaconAtMost

/-! Field embeddings preserve the critical point equations, including the rational coefficient. -/

namespace SigmaBeacon
noncomputable section
open SigmaSpin SigmaContact
open scoped Classical
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
variable {a b c x y z A Q R : ℂ} {s : ℚ} {p q r L i j : ℕ}
variable {K : Type} [Field K] [CharZero K] (ι ψ : K →+* ℂ)
variable {u w o m n : K}

lemma map_g (x : K) : ι (G x)=G (ι x) := by
  simp only [G,map_add,map_pow,map_one]

omit [CharZero K] in
lemma map_source : ι (source u w o)=source (ι u) (ι w) (ι o) := by
  simp only [source,map_mul,map_pow]

lemma transfer (t : Point s p q r (ι u) (ι w) (ι o)) :
    Point s p q r (ψ u) (ψ w) (ψ o) := by
  refine ⟨t.good,t.distinct,t.live,?_,?_,?_⟩
  · have e : source u w o=source (p:K) q r := by
      apply ι.injective
      simpa only [map_source,map_natCast] using t.input
    simpa only [map_source,map_natCast] using congrArg ψ e
  · have e : (u+1)*G w*G o=1 := by
      apply ι.injective
      simpa only [map_add,map_one,map_mul,map_g] using t.output
    simpa only [map_add,map_one,map_mul,map_g] using congrArg ψ e
  have e : 2*(1+(s:K))*(G w*G o)^2=(w+2)*G o+(s:K)*(o+2)*G w := by
    apply ι.injective
    simpa only [map_add,map_one,map_mul,map_g,map_pow,map_ofNat,map_ratCast] using t.tangent
  simpa only [map_add,map_one,map_mul,map_g,map_pow,map_ofNat,map_ratCast] using congrArg ψ e

#print axioms map_g
#print axioms map_source
#print axioms transfer
end
end SigmaBeacon
