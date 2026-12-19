import SigmaTallSamples
import SigmaDoublePick

/-! Independence after passing to a common parameter tuple and taking enough copies. -/

namespace SigmaTall
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cubic slope disc nextVal vanish common simple invariant invariant_pos invariant_size
  cast_cubic cast_slope cast_cross cast_next ord_strict unit_of unit_nat fee_bound ld at_fixed next_diff
  ld_div ld_pow diff_cubic diff_disc profit ord_prod select_bound)
open Finset
variable {width : ℕ}
open SigmaTri (cl prior contained zero shared)

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a y b : ℕ → (Step width) → ℕ}
variable {L : ℕ → ℕ} {T : Set (U u)}
open SigmaTables (constantField constants)
open SigmaBracketBound (base_iff finite_mem)
open SigmaTables (Broad plain coords)
open SigmaLookup (Small lookup read_mk)
open SigmaPaint (Sparse)
variable {J : Type} {c : ℕ → J} {f : ℕ → (Slot width) → ℕ} {t : ℕ → Sample}

lemma Samples.free (e : Samples u v V f T t) [Finite A]
    (h : AlgebraicIndependent ℚ (Z v s)) (m : ℕ) :
    ∃ p : Fin m → Choice t,independent v (fun j => index t (p j)) s f :=
  SigmaDouble.copiesAt e.growth s (fun n => f ∘ witness (t n))
    h (fun n => (e.uniform n).sparse) m
end

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a y b : ℕ → (Step width) → ℕ}
variable {L : ℕ → ℕ} {T : Set (U u)}
open SigmaTables (constantField constants)
open SigmaBracketBound (base_iff finite_mem)
open SigmaTables (Broad plain coords)
open SigmaLookup (Small lookup read_mk)
open SigmaPaint (Sparse)
variable {J : Type} {c : ℕ → J} {f : ℕ → (Slot width) → ℕ} {t : ℕ → Sample}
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
end

#print axioms Samples.free
#print axioms Accounts.many
end
end SigmaTall
