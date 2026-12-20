import SigmaGaleData

/-! Two neighboring moduli give a uniform upper bound on any admissible single-function score. -/

namespace SigmaGale
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaVolumeModel SigmaRelativeBudget SigmaSum
open IntermediateField
open SigmaCopies (pull pull_at)
open SigmaGenericPair (variableAt)
open SigmaTables (constants constantField plain Broad)
open SigmaLookup (rate rate_top Small)
open SigmaDune (Seed base)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {V a m w : ℕ → ℕ} {l : Tendsto V u atTop}
variable {I J A : Type} {T : Set (U u)} {s : ℕ → A → ℕ}
variable {c : ℕ → J} {f : ℕ → Fin 1 → ℕ} {d k : ℕ}
variable {X Y : U u} {ε : ℝ}
variable {r : ℕ → ℕ} {t : ℕ → Sample}
open SigmaRank (ld)
open SigmaIncline (Admits Along)
open SigmaDouble (closureOf)
variable {P : Derivation ℚ (U u) (U u)}
variable {e : Samples u v V (single a) T t}
variable {g : I → Choice t}
variable {z : A → U v} {x : I → U v} {D : A ⊕ I → Derivation ℚ (U v) (U v)}
variable {φ : I → U u →+* U v} {R B W : U u}
open SigmaExcess (excess earn earn_mean)
variable {M : ℕ → ℕ}

lemma Axis.barrier (h : Axis l a P) (y : Y∈base l a) (d : P Y≠0) (v : 0<ε)
    (e : 1≤((k:ℝ)+1)*ε) (b : ℕ) :
    ∀ᶠ i in u,¬Pays (Y.rep i) (modAt k b (V i)*(P Y).rep i) (4*(ε*rate V i)) := by
  by_contra z
  obtain ⟨T,n,t,c⟩ := finite y
  let m := modAt k b ∘ V
  let r := fun i => gap (m i) (a i)
  let w := fun i => next (m i) (a i)
  have p (i) : 0< m i := positive ..
  have s (i) : 0< w i := Nat.succ_pos _
  have g : Y≠0 := by intro q;apply d;rw [q,map_zero]
  have j : N u a≠0 := mk_ne_zero.mpr (h.seed.pos.mono fun _ v => Nat.cast_ne_zero.mpr v.ne')
  have f : Charts T (N u a) Y (N u m) (N u r) (N u w) P :=
    ⟨fun x o => h.fix x (t o),h.unit,c,equation u m a p,j,g,d,N_ne _ p,N_ne _ s⟩
  refine amplify h.seed n t (cheap k b) (r:=r) (fun _ => Nat.sub_le _ _)
    (cheap k b).size f v (profitable h.seed.pos (.of_forall p) (.of_forall s) g d ?_)
  filter_upwards [Ultrafilter.eventually_not.mpr z,length h.seed v e b] with i v₀ a₀
  obtain ⟨q,d,le,p,y⟩ := not_not.mp v₀
  refine ⟨q,d,?_,p,y⟩
  change ε*rate V i+log (next (modAt k b (V i)) (a i):ℝ)≤ d
  linarith only [le,a₀]

#print axioms Axis.barrier
end
end SigmaGale
