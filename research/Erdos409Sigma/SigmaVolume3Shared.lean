import SigmaVolume3Assemble
import SigmaVolume3Margins

/-! A common affine selection makes the per-row income arbitrarily small. -/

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

variable {H : ℕ → ℕ → ℝ} {ε : ℝ}


theorem affordable [Fintype B] (ax : Dual D a)
    (m : ∀ b j,plot u ψ b j∈field l a)
    (y : ∀ b,cube D (plot u ψ b)=dets u ν b)
    (p : ∀ᶠ i in u,0<a i 0) (b : ∀ᶠ i in u,∀ j,a i j<N i^6)
    (d : Broad u N a) (j : AlgebraicIndependent (lookup l plain) (coords u a))
    (h : Rule k K) (w : Works u N a ψ ν H k K) (uε : 0<ε) :
    ∀ᶠ i in u,∃ M,Band (N i) k K M ∧ H i M≤ε*rate N i := by
  by_contra bad
  have r := Ultrafilter.eventually_not.mpr bad
  push Not at r
  obtain ⟨T,F,inc,t₀⟩ := finite_presentation (x:=fun z : B × Fin 3 => plot u ψ z.1 z.2)
    (fun z => m _ _)
  obtain ⟨v,t,o,x,q⟩ := selectRows j d (SigmaDouble.small_labels l F inc) b h
  have e : Samples u v N a T k K t := ⟨o,x,q⟩
  obtain ⟨A,hA,s,acc⟩ := e.accounts l F inc
  obtain ⟨C,bnd⟩ := SigmaDouble.expenses (l:=e.top l) acc.small acc.pos
  obtain ⟨n,g⟩ := exists_nat_gt ((C+1)/ε)
  have j' : C+1 ≤ (Fintype.card (Fin n):ℝ)*ε := by
    rw [Fintype.card_fin]
    exact ((div_lt_iff₀ uε).mp g).le
  obtain ⟨f,ai⟩ := acc.independent n
  obtain ⟨D',co⟩ := coordinates ai
  have good := e.good p w f
  have non : ∀ i b j,lifts v (tray a f ψ) i b j≠0 := fun i b j =>
    mk_ne_zero.mpr (good.mono fun _ e => (e i).nx b j)
  have m₀ := make acc inc (fun b z => t₀ (b,z)) ax y co non
  exact exceeds (rate_top (e.top l)) j' bnd (e.high r f)
    (bound good acc.pos (rate_top (e.top l)) (small_vars acc b f) m₀ (by norm_num))

#print axioms affordable
end
end SigmaVolume3
