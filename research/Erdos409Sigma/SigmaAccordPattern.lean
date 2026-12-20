import SigmaAccordEarlier

/-! Aggregate the lower bound over many independent copies with the same labels. -/

namespace SigmaAccord
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open Finset
open SigmaTall (Step Slot Rows items array start independent reindex history
  Sample Samples Choice Accounts index exists_rows)
variable {width w : ℕ}
open SigmaTri (cl prior shared)
open SigmaCargo (included constant transport earlier)

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a d y b : ℕ → (Step width) → ℕ}

theorem amplify [Fintype A] {T : Set (U u)} {C : ℝ} (z : Tendsto V v atTop)
    (big : 2*(C+1) ≤ m) (rel : ∀ᶠ n in v,V n ≤ M n^2)
    (sp : ∀ᶠ n in v,∀ j,0< s n j)
    (sm : ∀ᶠ n in v,log ((∏ j,s n j:ℕ):ℝ) ≤ C*rate V n)
    (rp : ∀ᶠ n in v,∀ j,0< r (p j n)) (bnd : ∀ᶠ n in v,∀ j,r (p j n) ≤ M n^w)
    (gain : ∀ᶠ n in v,M n^(m*(w+1)) ≤ ∏ i,array p y n i)
    (g : ∀ᶠ n in v,∀ i,Row w (M n) (array p x n i) (array p a n i)
      (array p d n i) (array p y n i) (array p b n i))
    (q : ∀ j,Sum.elim (Z v (start p s r)) (Z v (array p x)) j ∈ small (rate_top z))
    (proj : ∀ j,Tendsto (p j) v u)
    (w₀ : ∀ j,∀ c∈T,pull (proj j) c ∈ Hull (Z v s))
    (t : triangular T (SigmaUltralog.N u r) (Z u x) (Z u a))
    (td : earlier T (SigmaUltralog.N u r) (Z u x) (Z u d))
    (ai : independent v p s (items r x)) : False := by
  obtain ⟨D,ax⟩ := coordinates (reindex ai)
  have e := transfer proj w₀ t
  have nn (j) : Z v (array p x) j ≠ 0 := ax.ai.ne_zero (.inr j)
  have f := transport proj w₀ td
  exact contradiction z gain big rel sp rp sm bnd g q ax (contained e nn) (included f)
    (constant (a:=fun j => Z v (array p a) j*Z v (array p x) j) ax e) (constant ax f)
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
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a d y b : ℕ → (Step width) → ℕ}
variable {L : ℕ → ℕ} {T : Set (U u)}

structure Pattern (w : ℕ) (u : Ultrafilter ℕ) (V L r : ℕ → ℕ) (x a d y b : ℕ → (Step width) → ℕ) : Prop where
  low : ∀ᶠ n in u,V n ≤ L (V n)^2
  high : ∀ᶠ n in u,L (V n) ≤ V n
  pos : ∀ᶠ n in u,0 < r n
  cap : ∀ᶠ n in u,r n ≤ L (V n)^w
  cell : ∀ᶠ n in u,∀ i,Row w (L (V n)) (x n i) (a n i) (d n i) (y n i) (b n i)
  gain : ∀ᶠ n in u,L (V n)^(w+1)≤ ∏ i,y n i
  bound : ∀ᶠ n in u,∀ j,items r x n j ≤ V n^width

lemma Pattern.strict (e : Pattern w u V L r x a d y b) (l : Tendsto V u atTop) :
    ∀ᶠ n in u,∀ j,items r x n j < V n^(width+1) := by
  filter_upwards [e.bound,l.eventually (eventually_gt_atTop 1)] with n h k j
  exact (h j).trans_lt (Nat.pow_lt_pow_right k (by omega))
lemma bundle {p : Fin m → ℕ → ℕ} {W : ℕ → ℕ}
    (h : Pattern w u V L r x a d y b) (pr : ∀ j,Tendsto (p j) v u) (eq : ∀ j n,V (p j n)=W n) :
    ∀ᶠ n in v,L (W n)^(m*(w+1))≤ ∏ i,array p y n i := by
  have all : ∀ᶠ n in v,∀ i,L (W n)^(w+1)≤ ∏ j,y (p i n) j := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [(pr i).eventually h.gain] with n hn
    rwa [←eq i]
  filter_upwards [all] with n hn
  rw [Fintype.prod_equiv (ofLex : Rows width m ≃ Fin m × Step width) (array p y n)
    (fun ij => y (p ij.1 n) ij.2) (fun _ => rfl),Fintype.prod_prod_type,mul_comm m,pow_mul]
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    (Finset.prod_le_prod (s:=univ) (f:=fun _ => L (W n)^(w+1)) (g:=fun i => ∏ j,y (p i n) j)
      (fun i _ => hn i))
end

#print axioms amplify
#print axioms Pattern.strict
#print axioms bundle
end
end SigmaAccord
