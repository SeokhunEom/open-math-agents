import SigmaGaleRepresentative

/-! A placewise lower bound translates to a benefit after paying the logarithm of the shifted integer. -/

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

def Pays (x y : ℚ) (B : ℝ) :=
  ∃ p : Place ℚ → ℝ,∃ C : ℝ,B≤ C ∧ HasMean p C ∧
    ∀ v,0< p v → p v≤ SigmaExcess.income x (y/x) v

lemma profitable (pa : ∀ᶠ i in u,0< a i) (pm : ∀ᶠ i in u,0< M i) (pw : ∀ᶠ i in u,0< w i)
    (nx : X≠0) (ny : Y≠0)
    (h : ∀ᶠ i in u,Pays (X.rep i) (M i*Y.rep i) (ε*rate V i+log (w i:ℝ))) :
    Benefit V (pair X (N u w)) (rates (N u a) (N u M) (N u w) X Y) ε := by
  filter_upwards [pa,pm,pw,away nx,away ny,h,representative a M w X Y] with i p m t n d s r
  obtain ⟨g,C,e,c,j⟩ := s
  have z := (c.add (hasMean_log (a i/(M i:ℚ)))).sub (hasMean_arch (log (w i:ℝ)))
  rw [add_zero] at z
  refine ⟨_,le_sub_iff_add_le.mpr e,_,z,?_⟩
  intro v
  obtain ⟨b,y⟩ := price p m t n d (j v)
  refine ⟨b,?_⟩
  rw [(r b).1,(r b).2]
  exact y

#print axioms Pays
#print axioms profitable
end
end SigmaGale
