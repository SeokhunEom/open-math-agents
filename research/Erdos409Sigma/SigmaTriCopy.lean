import SigmaTriPattern

/-! Transfer every local bound and cell to finitely many projections at the same level. -/

namespace SigmaTri
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Finset SigmaRank
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a y b : ℕ → Step → ℕ}
variable {L : ℕ → ℕ} {T : Set (U u)}

theorem Pattern.prohibit [Fintype A] {W : ℕ → ℕ} {C : ℝ}
    (h : Pattern u V L r x a y b) (l₀ : Tendsto W v atTop)
    (big : 2*(C+1) ≤ m) (lower : ∀ᶠ n in v,W n ≤ L (W n)^2)
    (sp : ∀ᶠ n in v,∀ j,0< s n j)
    (sm : ∀ᶠ n in v,log ((∏ j,s n j:ℕ):ℝ) ≤ C*rate W n)
    (q : ∀ j,Sum.elim (Z v (start p s r)) (Z v (array p x)) j ∈ small (rate_top l₀))
    (proj : ∀ j,Tendsto (p j) v u) (eq : ∀ j n,V (p j n)=W n)
    (w : ∀ j,∀ c∈T,pull (proj j) c ∈ Hull (Z v s))
    (t : triangular T (SigmaUltralog.N u r) (Z u x) (Z u a))
    (ai : independent v p s (items r x)) : False := by
  refine amplify (M:=L ∘ W) (y:=y) (b:=b) l₀ big lower sp sm ?_ ?_ ?_ q proj w t ai
  · exact eventually_all.mpr fun j => (proj j).eventually h.pos
  · apply eventually_all.mpr
    intro j
    filter_upwards [(proj j).eventually h.cap] with n hn
    rwa [Function.comp_apply,←eq j]
  apply eventually_all.mpr
  rintro i
  obtain ⟨⟨k,i⟩,rfl⟩ := toLex.surjective i
  filter_upwards [(proj k).eventually h.cell] with n hn
  rw [Function.comp_apply,←eq k]
  exact hn i

#print axioms Pattern.prohibit
end
end SigmaTri
