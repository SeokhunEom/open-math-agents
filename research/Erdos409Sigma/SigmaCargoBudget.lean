import SigmaCargoTransfer
import SigmaCargoBalance

/-! A triangular array of marked and auxiliary primes with bounded coefficients has limited gain. -/

namespace SigmaCargo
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
open Finset
variable {width : ℕ}
open SigmaTri (normalize)

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
variable {u : Ultrafilter ℕ} {T : ℕ → ℝ}
open IntermediateField
variable {I H : Type} [Fintype I] [Fintype H]
variable {s : ℕ → H → ℕ} {x a p y b : ℕ → I → ℕ} {M : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {V : ℕ → ℕ} {l : Tendsto V u atTop}

theorem account [LinearOrder I] (t : Tendsto T u atTop)
    (g : ∀ᶠ n in u,∀ i,Row width (M n) (x n i) (a n i) (p n i) (y n i) (b n i))
    (sp : ∀ᶠ n in u,∀ j,0 < s n j)
    (q : ∀ j,Sum.elim (Z u s) (Z u x) j ∈ small t)
    {D : H ⊕ I → Derivation ℚ (U u) (U u)}
    (ax : Coordinates (Sum.elim (Z u s) (Z u x)) D)
    (v : ∀ j,Z u a j ∈ Hull (Sum.elim (Z u s) (Z u x)))
    (vp : ∀ j,Z u p j ∈ Hull (Sum.elim (Z u s) (Z u x)))
    (z : ∀ i j,j ≤ i → D (.inr i) (Z u a j * Z u x j^2)=0)
    (zp : ∀ i j,j ≤ i → D (.inr i) (Z u p j)=0) :
    ∀ᶠ n in u,profit (∏ j,s n j) (y n) ≤ charge ℚ ℚ + 1/2*T n := by
  let r := Z u s
  let f := charts (width:=width) r (Z u x) (Z u a) (Z u p)
  let τ := (∏ j,r j)*(∏ i,Z u x i)
  have rn (j : H) : r j ≠ 0 :=
    mk_ne_zero.mpr (sp.mono fun _ h => Nat.cast_ne_zero.mpr (h j).ne')
  have nx (i) (c) := (regular g i c).1
  have n : ∀ c j,f c j ≠ 0 := by
    rintro c (j|i)
    · exact rn j
    exact nx i _
  have nz : τ ≠ 0 := mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => rn j)
    (prod_ne_zero_iff.mpr fun i _ => nx i .base)
  have e (c) : volume (Z u x) (Z u a) (Z u p) c = SigmaVolumeModel.logdet D (f c)*τ :=
    evaluate ax rn nx z zp c
  have m (c) : SigmaVolumeModel.logdet D (f c) ≠ 0 :=
    left_ne_zero_of_mul (by rw [←e]; exact prod_ne_zero_iff.mpr fun i _ => (regular g i _).2)
  let : Nonempty (I → Chart width) := ⟨fun _ => .base⟩
  have budget := ax.budget t q (inside v vp) (fun c => SigmaVolumeModel.logged.mp (m c))
  exact enough g sp (normalize budget n m nz e)
end

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
variable {u : Ultrafilter ℕ} {T : ℕ → ℝ}
open IntermediateField
variable {I H : Type} [Fintype I] [Fintype H]
variable {s : ℕ → H → ℕ} {x a p y b : ℕ → I → ℕ} {M : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLookup (rate rate_top)
variable {A : Type} [Fintype A] {s₀ : ℕ → A → ℕ} {C : ℝ} {m : ℕ} {r : ℕ → Fin m → ℕ}

theorem contradiction [LinearOrder I] (l₀ : Tendsto V u atTop)
    (d : ∀ᶠ n in u,M n^(m*(width+1))≤ ∏ i,y n i)
    (big : 2*(C+1) ≤ m) (rel : ∀ᶠ n in u,V n ≤ M n^2)
    (sp : ∀ᶠ n in u,∀ j,0< s₀ n j) (rp : ∀ᶠ n in u,∀ j,0< r n j)
    (sm : ∀ᶠ n in u,log ((∏ j,s₀ n j:ℕ):ℝ) ≤ C*rate V n)
    (bnd : ∀ᶠ n in u,∀ j,r n j ≤ M n^width)
    (g : ∀ᶠ n in u,∀ i,Row width (M n) (x n i) (a n i) (p n i) (y n i) (b n i))
    (q : ∀ j,Sum.elim (Z u (fun n => Sum.elim (s₀ n) (r n))) (Z u x) j ∈ small (rate_top l₀))
    {D : (A ⊕ Fin m) ⊕ I → Derivation ℚ (U u) (U u)}
    (ax : Coordinates (Sum.elim (Z u (fun n => Sum.elim (s₀ n) (r n))) (Z u x)) D)
    (v : ∀ j,Z u a j ∈ Hull (Sum.elim (Z u (fun n => Sum.elim (s₀ n) (r n))) (Z u x)))
    (vp : ∀ j,Z u p j ∈ Hull (Sum.elim (Z u (fun n => Sum.elim (s₀ n) (r n))) (Z u x)))
    (z : ∀ i j,j ≤ i → D (.inr i) (Z u a j * Z u x j^2)=0)
    (zp : ∀ i j,j ≤ i → D (.inr i) (Z u p j)=0) : False := by
  have pos : ∀ᶠ n in u,∀ j,0< Sum.elim (s₀ n) (r n) j := by
    filter_upwards [sp,rp] with n s₁ r₁
    rintro (j|j)
    · exact s₁ j
    exact r₁ j
  have k := account (rate_top l₀) g pos q ax v vp z zp
  suffices ∀ᶠ _ in (u : Filter ℕ),False from this.exists.choose_spec
  filter_upwards [k,rel,sp,rp,sm,bnd,d,l₀.eventually (eventually_gt_atTop 0),
    (rate_top l₀).eventually (eventually_gt_atTop (2*charge ℚ ℚ))] with n kn t s₁ r₁ e f w h j
  have c : rate V n ≤ charge ℚ ℚ + 1/2*rate V n :=
    (overflow big h t s₁ r₁ e f w).trans kn
  linarith only [c,j]
end

#print axioms account
#print axioms contradiction
end
end SigmaCargo
