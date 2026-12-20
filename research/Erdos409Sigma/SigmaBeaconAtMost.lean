import SigmaBeaconEscapes
import SigmaBeaconRatios

/-! At most one prime ratio can have valuation strictly greater than one. -/

namespace SigmaBeacon
noncomputable section
open SigmaSpin SigmaContact
open scoped Classical
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
variable {a b c x y z A Q R : ℂ} {s : ℚ} {p q r L i j : ℕ}

lemma swap_last (h : Escape v s x z y) : Escape v s x y z := by
  unfold Escape Admissible Sparse at *
  tauto

lemma rotate (h : Escape v s y z x) : Escape v s x y z := by
  unfold Escape Admissible Sparse at *
  tauto

structure Point (s : ℚ) (p q r : ℕ) (A Q R : ℂ) : Prop where
  good : Ready s p ∧ Ready s q ∧ Ready s r
  distinct : p≠q ∧ p≠r ∧ q≠r
  live : s≠0 ∧ 1+s≠0
  input : source A Q R=source (p:ℂ) q r
  output : (A+1)*G Q*G R=1
  tangent : 2*(1+(s:ℂ))*(G Q*G R)^2=(Q+2)*G R+(s:ℂ)*(R+2)*G Q

lemma at_most_one (t : Point s p q r A Q R) :
    ¬Two (v (A/p)) (v (Q/q)) (v (R/r)) := by
  obtain ⟨a,b,c⟩ := t.good
  obtain ⟨d,e,f⟩ := t.distinct
  have h := congrArg v (ratio_product a.1.ne_zero b.1.ne_zero c.1.ne_zero t.input)
  rw [source,v.map_mul,v.map_pow,v.map_mul,map_one] at h
  intro g
  apply no_escape v t.output (weights t.output t.tangent)
  rcases remaining h g with ⟨u,l,m⟩|⟨u,l,m⟩|⟨u,l,m⟩
  · exact escape v t.live.1 t.live.2 a b d (ratio_large v a.1 u) (ratio_large v b.1 l)
      (ratio_small v c.1 m)
  · exact swap_last v (escape v t.live.1 t.live.2 a c e (ratio_large v a.1 u)
      (ratio_large v c.1 l) (ratio_small v b.1 m))
  exact rotate v (escape v t.live.1 t.live.2 b c f (ratio_large v b.1 u)
    (ratio_large v c.1 l) (ratio_small v a.1 m))

#print axioms swap_last
#print axioms rotate
#print axioms at_most_one
end
end SigmaBeacon
