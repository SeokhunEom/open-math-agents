import SigmaTriNoSix
import SigmaTriOrdered
import SigmaTriGreedy

/-! Any selection of six positions satisfying the cell hypotheses is a pattern. -/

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
open SigmaGenericPair (variableAt)
variable {Q A₀ Y B : I → ℕ → ℕ}

structure Series (u : Ultrafilter ℕ) (V L r : ℕ → ℕ) (Q A Y B : I → ℕ → ℕ) : Prop where
  low : ∀ᶠ n in u,V n ≤ L (V n)^2
  high : ∀ᶠ n in u,L (V n) ≤ V n
  pos : ∀ᶠ n in u,0 < r n
  cap : ∀ᶠ n in u,r n ≤ L (V n)^5
  cell : ∀ i,∀ᶠ n in u,Cell (L (V n)) (Q i n) (A i n) (Y i n) (B i n)
  many : Broad u V r

abbrev mark (Q : I → ℕ → ℕ) (g : Step → I) (n : ℕ) (j : Step) := Q (g j) n

lemma Series.select (h : Series u V L r Q A₀ Y B) (g : Step → I) :
    Pattern u V L r (mark Q g) (mark A₀ g) (mark Y g) (mark B g) :=
  ⟨h.low,h.high,h.pos,h.cap,eventually_all.mpr fun i => h.cell (g i)⟩

abbrev val (u : Ultrafilter ℕ) (Q : I → ℕ → ℕ) := variableAt u ∘ Q
abbrev source (u : Ultrafilter ℕ) (Q A : I → ℕ → ℕ) (j : I) :=
  val u A j * val u Q j^2

lemma Series.fresh (l : Tendsto V u atTop) (h : Series u V L r Q A₀ Y B) (g : Step → I)
    (p : ∀ i,source u Q A₀ (g i)∈(adjoin (constants l)
        (insert (variableAt u r) ((val u Q ∘ g) '' Set.Iio i))).acl ∧
      val u Q (g i)∉(adjoin (constants l)
        (insert (variableAt u r) ((val u Q ∘ g) '' Set.Iio i))).acl) : False := by
  refine noSix l (h.select g) h.many (fun i => mem_acl.mp (p i).1) ?_
  exact ordered (initial l h.many) (fun i => (p i).2)

#print axioms Series.select
#print axioms Series.fresh
end
end SigmaTri
