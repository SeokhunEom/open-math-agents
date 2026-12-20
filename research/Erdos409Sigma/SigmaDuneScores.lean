import SigmaDuneSample

/-! All selected copies satisfy the lower bound with the same level function. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaLookup (rate rate_top)
open SigmaDouble (Band Rule)

open SigmaVolumeModel SigmaRelativeBudget SigmaVolumeTest
open SigmaDouble (lift Samples Sample index Choice column level shifted modulus offset slope
  Accounts source rationalDer carrier closureOf matches_pair Match)
open SigmaTables (Partial Surface constants input coords plain Broad)
open SigmaLookup (lookup)
open SigmaGenericPair (variableAt pair)
open SigmaCopies (pull pull_at)
open SigmaUltralog (Z)
variable {u v : Ultrafilter ℕ} {N a q w M : ℕ → ℕ} {l : Tendsto N u atTop}
variable {T : Set (U u)} {k K : ℕ} {t : ℕ → Sample}
variable {J I A : Type} {X Y : J → U u} {s : ℕ → A → ℕ} {P Q : Partial l}
variable {e : Samples u v N a q T k K t} {g : I → Choice t}
variable {δ ε : ℝ}

abbrev maps (e : Samples u v N a q T k K t) (g : I → Choice t) :=
  fun i => pull (e.projects (g i))

theorem scores [Finite J] [Finite I] (e : Samples u v N a q T k K t)
    (p : ∀ᶠ i in u,0< a i) (r : Gain N a q X Y δ k K) (g : I → Choice t) :
    ∀ᶠ n in v,∀ i,Scores
      (rows (Z v (column g a)) (Z v (column g q)) (Z v (shifted g a q)) (copies (maps e g) X) i)
      (weights (variableAt v (modulus ∘ t)) (Z v (column g a)) (Z v (column g q))
        (Z v (shifted g a q)) (copies (maps e g) Y) i) n (δ*rate (level N t) n) := by
  apply eventually_all.mpr
  intro i
  let data := fun (W : J → U u) n j => (W j).rep (index t (g i) n)
  have eq (W : J → U u) : copies (maps e g) W i=lift v (data W) :=
    funext fun j => (e.lift g (W j) i).symm
  unfold rows weights
  rw [eq,eq]
  apply transport (u:=v) (a:=a ∘ index t (g i)) (q:=q ∘ index t (g i))
    (w:=fun n => shifted g a q n i) (M:=modulus ∘ t)
    (H:=fun n => δ*rate (level N t) n) (positive e p g i)
  filter_upwards [(e.projects (g i)).eventually r] with n z
  unfold rate
  rw [←e.scale (g i)]
  exact z _ (e.band n (g i))

#print axioms maps
#print axioms scores
end
end SigmaDune
