import SigmaPitchPole

/-! The derivative of the output itself pays whenever it does not vanish modulo the prime. -/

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

lemma scalar (b y : ℕ → ℕ) :
    ∀ᶠ i in u,((b i:ℚ)*(y i:ℚ)^2)=(N u b*N u y^2).rep i := by
  apply mk_eq_iff.mp
  change liftQ u ((fun i => (b i:ℚ)) * (fun i => (y i:ℚ))^2)=_
  rw [map_mul,map_pow]
  rfl

lemma regular_price (p : ∀ᶠ i in u,(y i).Prime) (t : ∀ᶠ i in u,0< b i)
    (h : ¬Vanishes u y (D (N u b*N u y^2))) (k : ld D (N u b*N u y^2)∉place u y) :
    Pays u y (N u b*N u y^2) (ld D (N u b*N u y^2)) := by
  let Y := N u b*N u y^2
  have nn : Y≠0 := mul_ne_zero (mk_ne_zero.mpr (t.mono fun _ e => Nat.cast_ne_zero.mpr e.ne'))
    (pow_ne_zero 2 (prime_nz p))
  have m : D Y=ld D Y*Y := (div_mul_cancel₀ _ nn).symm
  unfold Pays
  filter_upwards [t,p,unbounded p h,multiply m,away (nonzero k),scalar (u:=u) b y]
    with i hi py d e n g v j
  have hb : (b i:ℤ)≠0 := by exact_mod_cast hi.ne'
  have hy : (y i:ℤ)≠0 := by exact_mod_cast py.ne_zero
  have bound : step v.place≤ ord v (y i:ℤ) := by
    apply ord.nonunit v hy
    intro h
    rw [ord,h,Real.log_one,neg_zero] at j
    exact lt_irrefl _ j
  have f := Real.log_nonneg (d v j)
  change 0≤ log (v.abv ((D Y).rep i)) at f
  change _=Y.rep i at g
  have l : (b i:ℚ)*(y i:ℚ)^2=(((b i:ℤ)*(y i:ℤ)^2:ℤ):ℚ) := by push_cast; rfl
  have nz := mul_ne_zero hb (pow_ne_zero 2 hy)
  rw [←e,←g,l,map_mul,Real.log_mul (v.abv.pos n).ne' (ord.pos v nz).ne'] at f
  have sq := ord.sq v hb hy
  unfold ord at sq
  unfold ord at bound ⊢
  change _ + fee (Y.rep i) v.place ≤ log (v.abv ((ld D Y).rep i))
  have f₀ := ord.nonneg v (b i:ℤ)
  unfold ord at f₀
  linarith only [f,sq,bound,f₀,fee_bound (Y.rep i) v.place]

#print axioms scalar
#print axioms regular_price
end
end SigmaPitch
