import SigmaTriIndependent

/-! The shared tuple is independent of the number of selected entries, so its cost can be absorbed. -/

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
open SigmaTables (constantField constants)
open SigmaBracketBound (base_iff finite_mem)
open SigmaTables (Broad plain coords)
open SigmaLookup (Small lookup read_mk)
open SigmaPaint (Sparse)
variable {J : Type} {c : ℕ → J} {f : ℕ → Slot → ℕ} {t : ℕ → Sample}
variable {e : Samples u v V f T t}

structure Accounts (e : Samples u v V f T t) (l : Tendsto V u atTop)
    (s : ℕ → A → ℕ) : Prop where
  ai : AlgebraicIndependent ℚ (Z v s)
  bounded : ∀ j,Z v s j∈small (rate_top (e.top l))
  pos : ∀ᶠ n in v,∀ j,0< s n j
  named : ∀ g : Choice t,∀ c∈T,pull (e.projects g) c∈Hull (Z v s)

lemma Accounts.many [Fintype A] (h : Accounts e l s) :
    ∃ (m : ℕ) (C : ℝ) (p : Fin m → Choice t),2*(C+1) ≤ m ∧
      (∀ᶠ n in v,log ((∏ j,s n j:ℕ):ℝ) ≤ C*rate (level V t) n) ∧
      independent v (fun j => index t (p j)) s f := by
  obtain ⟨C,w⟩ := shared (l:=e.top l) h.bounded h.pos
  obtain ⟨m,b⟩ := exists_nat_ge (2*(C+1))
  obtain ⟨p,k⟩ := e.free h.ai m
  exact ⟨m,C,p,b,w,k⟩

#print axioms Accounts.many
end
end SigmaTri
