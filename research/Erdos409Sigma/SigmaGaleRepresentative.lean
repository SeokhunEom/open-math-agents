import SigmaGalePrice

/-! Evaluate both coordinates and both derivative ratios at rational representatives. -/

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

lemma representative (a M w : ℕ → ℕ) (X Y : U u) :
    ∀ᶠ n in u,∀ i,
      (pair X (N u w) i).rep n=(if i then X.rep n else (w n:ℚ)) ∧
      (rates (N u a) (N u M) (N u w) X Y i).rep n=
        (if i then (a n:ℚ)*Y.rep n/X.rep n else (a n:ℚ)/(M n*(w n:ℚ))) := by
  apply eventually_all.mpr
  intro i
  apply Eventually.and
  · apply Eventually.mono (p:=fun n => (if i then X.rep n else (w n:ℚ))=
        (pair X (N u w) i).rep n) _ (fun _ z => z.symm)
    apply mk_eq_iff.mp
    cases i
    · rfl
    exact mk_rep X
  apply Eventually.mono (p:=fun n => (if i then (a n:ℚ)*Y.rep n/X.rep n else
    (a n:ℚ)/(M n*(w n:ℚ)))=(rates (N u a) (N u M) (N u w) X Y i).rep n) _ (fun _ z => z.symm)
  apply mk_eq_iff.mp
  symm
  cases i
  · change N u a/(N u M*N u w)=_
    rw [N,N,N,liftQ,←map_mul,←mk_div]
    rfl
  change N u a*Y/X=_
  conv_lhs => rw [←mk_rep X,←mk_rep Y]
  rw [N,liftQ,←map_mul,←mk_div]
  rfl

#print axioms representative
end
end SigmaGale
