import SigmaKeelNoShift

/-! No balanced divisor of the initial triple generates the sampled value algebraically over the table field. -/

namespace SigmaBay
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
open SigmaGaps (Population first pos cut)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample Shape Possible)
open SigmaHeavy (Rough)
open SigmaFoam (Segment)
variable {u : Ultrafilter ℕ} {V H K W p x a b y z h m E G : ℕ → ℕ}
variable {k n d j : ℕ} {l : Tendsto V u atTop}
variable {I : Type} {c : ℕ → I}
variable {P : ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaFoam (Start Trace)
open SigmaOrbit (boundedHeight)
open SigmaGale (AtMost)
open SigmaDune (Seed)
open SigmaDenominators (nat_mem)
open Polynomial
open Real (log)
variable {J : ℕ → ℤ[X]} {C : ℕ → ℤ}
open SigmaTables (constants constantField)
open SigmaGenericPair (variableAt)
open SigmaFoam (path_small family_int)
variable {D q r : ℕ → ℕ} {F : ℕ → ℚ[X]}
open SigmaFoam (up up_eval path)
open SigmaDenominators (regular mem_regular)
variable {s : Sample u x V H K p}

lemma dash_pow (g : Dash u V a) (k : ℕ) : Dash u V (fun i => a i^k) := by
  intro d
  simpa only [←pow_mul] using g (k*d)

theorem Loop.impossible (v : Loop s a J h z) : False := by
  obtain ⟨F,f⟩ := v.affine
  have j := v.gap.mul v.gap
  have r : Dash u V (fun i => h i+2) := (v.gap.succ s.top).succ s.top
  obtain ⟨W,c,g⟩ := segment s j
  obtain ⟨C,t,b⟩ := trajectories s v.start j r
  have y := v.composition f t (v.ahead.mono fun i k => Nat.le_mul_of_pos_left (h i) k) b
  have q := ((SigmaRange.const s.top 5).mul v.gap).mul ((dash_pow f.denom 5).succ s.top)
  have l := SigmaGaps.shorter c.top (q.change c.ge)
  have e := SigmaGaps.shorter c.top (v.gap.change c.ge)
  have o : ∀ᶠ _i in (u : Filter ℕ),False := by
    filter_upwards [s.runs,v.positive,v.ahead,f.degree,f.point,g,b,y,l,e,v.start.value,
      v.endpt] with i u₀ d k m₀ n₀ g₀ b₀ y₀ l₀ e₀ p₀ a₀
    have h₀ := Nat.le_mul_of_pos_left (h i) k
    obtain ⟨d₀,z₀⟩ := SigmaKeel.translation b₀ g₀ u₀.triple d k h₀ m₀ n₀ y₀ l₀
    have w := SigmaKeel.no_shift b₀ g₀ u₀.triple d₀ le_rfl (by omega) k e₀.le (by omega) z₀
    have w₀ := sub_eq_zero.mp w
    rw [w₀] at a₀
    have t₀ : x (p i)=x (p i+h i) := Nat.cast_injective (p₀.symm.trans a₀)
    have b₁ := s.chain.inc.injective t₀
    omega
  exact o.exists.choose_spec

theorem independent (s : Sample u x V H K p) (miss : ∀ j,¬Squarefree (x j))
    (band : ∀ᶠ i in u,InBand V H K q x p i) :
    N u (origin x p)∉SigmaDune.base s.top q := by
  intro e
  obtain ⟨a,J,h,z,v⟩ := loop s miss band e
  exact v.impossible

#print axioms dash_pow
#print axioms Loop.impossible
#print axioms independent
end
end SigmaBay
