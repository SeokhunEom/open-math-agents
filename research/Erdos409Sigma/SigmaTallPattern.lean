import SigmaTallLayout

/-! Independent samples with the same small labels give the prohibited triangular configuration. -/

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

theorem amplify [Fintype A] {T : Set (U u)} {C : ℝ} (z : Tendsto V v atTop)
    (big : 2*(C+1) ≤ m) (rel : ∀ᶠ n in v,V n ≤ M n^2)
    (sp : ∀ᶠ n in v,∀ j,0< s n j)
    (sm : ∀ᶠ n in v,log ((∏ j,s n j:ℕ):ℝ) ≤ C*rate V n)
    (rp : ∀ᶠ n in v,∀ j,0< r (p j n)) (bnd : ∀ᶠ n in v,∀ j,r (p j n) ≤ M n^width)
    (g : ∀ᶠ n in v,∀ i,Cell width (M n) (array p x n i) (array p a n i)
      (array p y n i) (array p b n i))
    (q : ∀ j,Sum.elim (Z v (start p s r)) (Z v (array p x)) j ∈ small (rate_top z))
    (proj : ∀ j,Tendsto (p j) v u)
    (w : ∀ j,∀ c∈T,pull (proj j) c ∈ Hull (Z v s))
    (t : triangular T (SigmaUltralog.N u r) (Z u x) (Z u a))
    (ai : independent v p s (items r x)) : False := by
  obtain ⟨D,d⟩ := coordinates (reindex ai)
  have e := transfer proj w t
  have nn (j) : Z v (array p x) j ≠ 0 := d.ai.ne_zero (.inr j)
  exact contradiction z (rows_count (width:=width) m) big rel sp rp sm bnd g q d (contained e nn) (zero d e)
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

structure Pattern (u : Ultrafilter ℕ) (V L r : ℕ → ℕ) (x a y b : ℕ → (Step width) → ℕ) : Prop where
  low : ∀ᶠ n in u,V n ≤ L (V n)^2
  high : ∀ᶠ n in u,L (V n) ≤ V n
  pos : ∀ᶠ n in u,0 < r n
  cap : ∀ᶠ n in u,r n ≤ L (V n)^width
  cell : ∀ᶠ n in u,∀ i,Cell width (L (V n)) (x n i) (a n i) (y n i) (b n i)

lemma rootBound {M x a y b : ℕ} (w : Cell width M x a y b) : x ≤ M^width :=
  le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) x)
    ((Nat.le_mul_of_pos_left _ w.pa.pos).trans w.cap)

lemma Pattern.bound (e : Pattern u V L r x a y b) :
    ∀ᶠ n in u,∀ j,items r x n j ≤ V n^width := by
  filter_upwards [e.high,e.cap,e.cell] with n h k z
  rintro (_|i)
  · exact k.trans (Nat.pow_le_pow_left h _)
  exact (rootBound (z i)).trans (Nat.pow_le_pow_left h _)

lemma Pattern.strict (e : Pattern u V L r x a y b) (l : Tendsto V u atTop) :
    ∀ᶠ n in u,∀ j,items r x n j < V n^(width+1) := by
  filter_upwards [e.bound,l.eventually (eventually_gt_atTop 1)] with n h k j
  exact (h j).trans_lt (Nat.pow_lt_pow_right k (by omega))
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
end

#print axioms amplify
#print axioms Pattern.strict
#print axioms Pattern.prohibit
end
end SigmaTall
