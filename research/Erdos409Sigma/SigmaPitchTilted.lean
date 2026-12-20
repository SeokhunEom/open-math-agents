import SigmaPitchMenu

/-! A rationally dependent triple pays one prime with no dependence of the gain on the slope. -/

namespace SigmaPitch
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
variable {u : Ultrafilter ℕ} {s : ℚ} {V a q r y b : ℕ → ℕ}
variable {x z w : U u} {P : Subfield (U u)} {D : Derivation ℚ (U u) (U u)}
open SigmaSpin (input fixedPart)
open SigmaContact (output G)
open SigmaIncline (Admits Mode local_price lift_options point ratio Split earn)
open SigmaCargo (Pair)
open SigmaSpin (Room)
variable {M : ℕ → ℕ} {k : ℕ}
open IntermediateField
variable {J J' : Type} {E : IntermediateField ℚ (U u)}
variable {t : U u}

theorem tilted (l : Tendsto M u atTop) (p : matchesAt k u M a q r y b)
    (room : ∀ᶠ i in u,Room s (a i) (q i) (r i)) (sn : s≠0) (sv : 1+s≠0)
    (t : N u a*(N u q*N u r)^2∈E) (hq : N u q∈E) (hr : N u r∈E)
    (d : Knows D s a q r) (v : D (N u q)=1) :
    Menu (Charts k) E (N u q) (N u a*(N u q*N u r)^2) (chord s (N u q) (N u r)) y := by
  have nq : N u q≠0 := prime_nz (p.mono fun _ h => h.px)
  have nr : N u r≠0 := prime_nz (p.mono fun _ h => h.pq)
  have na : N u a≠0 := prime_nz (p.mono fun _ h => h.pa)
  have ly : Tendsto y u atTop := tendsto_atTop.2 fun j =>
    ((l.eventually (eventually_ge_atTop j)).and p).mono fun _ e => e.1.trans e.2.high.le
  obtain ⟨ca,cq,cr⟩ := normalized D nq nr na d.1 d.2 v
  have h : SigmaSpin.Sample u (motion (N u q) D) s a q r y :=
    ⟨room,p.mono fun _ e => e.pa,p.mono fun _ e => e.px,p.mono fun _ e => e.pq,
      p.mono fun _ e => e.py,sn,sv,ca,cq,cr⟩
  obtain ⟨x,m,z,w,f⟩ := choice h ly (p.mono fun _ e => e.bp) (budget p ly) (next p)
  have g := enhance (s:U u) (p.mono fun _ e => split e) f
  refine Menu.convert (J:=Option Mode) ?_ (Sum.elim (fun _ => none) id) (fun j => ⟨.inr j,rfl⟩)
  refine ⟨_,_,?_,?_,?_,?_,g⟩
  · rintro (_|j)
    · exact members t hq hr nq nr m
    exact SigmaIncline.inner hq hr nq nr t _ j
  · rintro (_|j)
    · exact z
    exact SigmaIncline.pnz nq nr na j
  · rintro (_|j)
    · exact w
    exact SigmaIncline.rnz _ j
  intro δ h₁ h₂
  rintro (_|j)
  · exact proportional nq nr na d v m ⟨h₁,h₂⟩
  exact SigmaIncline.rates δ nq nr na h₁ ((deriv_chord δ nq nr).mp h₂) j

#print axioms tilted
end
end SigmaPitch
