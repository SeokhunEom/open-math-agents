import SigmaVolume3Transport
import SigmaVolume3Specialize

/-! Realize the shifted menu and the transported rows in a single frame. -/

namespace SigmaVolume3
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ} {a : ℕ → Fin 3 → ℕ}

open SigmaDouble (labels parameters nat_small along_map copiesAt)
variable {T : Set (U u)} {X : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample}

variable {e : Samples u v N a T k K t} {g : I → Choice t}

open SigmaDouble (closureOf rationalDer)
variable {D : Fin 3 → Partial l}
variable {d' : Columns A I → Derivation ℚ (U v) (U v)}

variable {B F : Type} [Field F]
variable {ψ : ℕ → B → Fin 3 → ℚ} {ν : ℕ → B → ℚ}


set_option maxHeartbeats 800000 in
theorem make (p : Accounts e l s) (inc : T ⊆ constants l)
    (m : ∀ b j,plot u ψ b j∈closureOf (named T a)) (ax : Dual D a)
    (y : ∀ b,cube D (plot u ψ b)=dets u ν b)
    (c₀ : Coordinates (vars (Z v s) (copy g a v)) d')
    (n : ∀ i b j,lifts v (tray a g ψ) i b j≠0) :
    Frame (Z v s) (copy g a v) (lifts v (tray a g ψ)) (ratios v (taxes a g ψ ν)) d' := by
  refine ⟨c₀,?_,?_,?_⟩
  · rintro i (_|b) j
    · rw [tray_none]
      have w := p.mem g i
      have h₁ := initial (Z v s) (copy g a v) i 1
      have h₂ := initial (Z v s) (copy g a v) i 2
      fin_cases j <;> assumption
    rw [tray_some e]
    exact Account.mem p _ (m _ _)
  · intro i b
    have t₀ : ratios v (taxes a g ψ ν) i b*∏ j,lifts v (tray a g ψ) i b j =
        ratios v (figures g ν) i b :=
      eval_logs (fun n => tray a g ψ n i) (fun n => figures g ν n i) b (n i b)
    rw [t₀]
    cases b with
    | none =>
      rw [tray_none,figures_none,cube_first _ _ _ (fun k => by simp [along_x c₀])
        (fun k => by simp [along_x c₀]),p.motion g c₀]
      simp [along_x c₀]
    | some b =>
      rw [tray_some e,figures_some e,←y]
      exact cube_map _ _ _ (fun k j => Account.dual p i c₀ inc ax k (m b j))
  · rintro i j ne k (_|b) n
    · rw [tray_none]
      have w := p.motion g c₀ i j k
      fin_cases n <;> simp [w,along_x c₀,ne]
    rw [tray_some e]
    exact Account.off p j c₀ _ _ ne (m _ _)

#print axioms make
end
end SigmaVolume3
