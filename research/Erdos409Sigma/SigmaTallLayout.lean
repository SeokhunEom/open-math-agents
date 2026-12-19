import SigmaTallBudget
import SigmaTriPrefix

/-! Lexicographic ordering of bundles of rows in an arbitrary fixed width. -/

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

abbrev Step (width : ℕ) := Fin (width+1)
abbrev Slot (width : ℕ) := Option (Step width)
abbrev Rows (width m : ℕ) := Fin m ×ₗ (Step width)

def place : (H ⊕ Fin m) ⊕ Rows width m → (Fin m × (Slot width)) ⊕ H :=
  Sum.elim (Sum.elim Sum.inr (fun i => .inl (i,none)))
    (fun j => .inl ((ofLex j).1,some (ofLex j).2))

lemma place_inj : Function.Injective (place (width:=width) (H:=H) (m:=m)) := by
  rintro ((j|i)|i) ((k|l)|l) g <;> simp only [place,Sum.elim_inl,Sum.elim_inr,
    Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,Prod.mk.injEq,Option.some.injEq] at g ⊢
  · exact g
  · exact g.1
  · exact g.2
  · exact g.2
  exact ofLex.injective (Prod.ext g.1 g.2)

lemma rows_count (m) : Fintype.card (Rows width m) = m*(width+1) := by
  rw [Fintype.card_congr (ofLex : Rows width m ≃ Fin m × (Step width)),Fintype.card_prod,Fintype.card_fin]
  simp [Step]

def array (p : Fin m → ℕ → ℕ) (x : ℕ → (Step width) → ℕ) (n : ℕ) (i : Rows width m) :=
  x (p (ofLex i).1 n) (ofLex i).2

def items (r : ℕ → ℕ) (x : ℕ → (Step width) → ℕ) (n : ℕ) : (Slot width) → ℕ
  | none => r n
  | some j => x n j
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

abbrev start (p : Fin m → ℕ → ℕ) (s : ℕ → A → ℕ) (r : ℕ → ℕ) (n : ℕ) :=
  Sum.elim (s n) (fun j => r (p j n))

def independent (v : Ultrafilter ℕ) (p : Fin m → ℕ → ℕ) (s : ℕ → A → ℕ) (f : ℕ → (Slot width) → ℕ) :=
  AlgebraicIndependent ℚ (Z v (fun n => Sum.elim
    (fun i : Fin m × (Slot width) => f (p i.1 n) i.2) (s n)))

lemma reindex (h : independent v p s (items r x)) :
    AlgebraicIndependent ℚ (Sum.elim (Z v (start p s r)) (Z v (array p x))) := by
  unfold independent at h
  convert! h.comp (place (width:=width)) place_inj using 1
  funext j
  rcases j with (j|j)|j <;> rfl

lemma on_earlier {j : Rows width m} {l : (Step width)} (h : l < (ofLex j).2) :
    toLex ((ofLex j).1,l) < j := by
  obtain ⟨⟨c,k⟩,rfl⟩ := toLex.surjective j
  exact Prod.Lex.right _ h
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

def history (T : Set F) (r : F) (x : (Step width) → F) (i : (Step width)) := T ∪ insert r (x '' Set.Iio i)

def triangular (T : Set F) (r : F) (x a : (Step width) → F) :=
  ∀ i,a i*x i^2∈cl (history T r x i)

lemma replace {T : Set F} {r : F} {x a : (Step width) → F} (t : triangular T r x a)
    (φ : F →+* E) (i) (B : Set E) (w : ∀ c∈T,φ c∈cl B)
    (b : φ r∈B) (q : ∀ j,j< i → φ (x j)∈B) :
    φ (a i)*φ (x i)^2∈cl B := by
  have z : φ (a i*x i^2) ∈ cl (φ.toRatAlgHom '' history T r x i) := by
    rw [cl,←adjoin_map]
    exact (map_mem_acl φ.toRatAlgHom).mpr (t i)
  have e : cl (φ.toRatAlgHom '' history T r x i) ≤ cl B := by
    unfold cl
    rw [←acl_acl (adjoin ℚ B)]
    apply acl_mono
    apply adjoin_le_iff.mpr
    rintro _ ⟨c,h,rfl⟩
    rcases h with h|rfl|⟨j,h,rfl⟩
    · exact w _ h
    · exact le_acl _ (subset_adjoin ℚ _ b)
    exact le_acl _ (subset_adjoin ℚ _ (q _ h))
  rw [←map_pow,←map_mul]
  exact e z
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

lemma transfer {T : Set (U u)} (g : ∀ j,Tendsto (p j) v u)
    (e : ∀ j,∀ t∈T,pull (g j) t ∈ Hull (Z v s))
    (t : triangular T (SigmaUltralog.N u r) (Z u x) (Z u a)) (j : Rows width m) :
    Z v (array p a) j * Z v (array p x) j^2 ∈
      cl (prior (Z v (start p s r)) (Z v (array p x)) j) := by
  obtain ⟨⟨k,i⟩,rfl⟩ := toLex.surjective j
  let B := prior (Z v (start p s r)) (Z v (array p x)) (toLex (k,i))
  have w : Hull (Z v s) ≤ cl B := by
    apply acl_mono
    apply adjoin.mono
    rintro _ ⟨b,rfl⟩
    exact .inl ⟨.inl b,rfl⟩
  have z := replace t (pull (g k)) i B (fun c h => w (e k _ h))
  have c : pull (g k) (SigmaUltralog.N u r) ∈ B := by
    rw [show SigmaUltralog.N u r=SigmaGenericPair.variableAt u r from rfl,pull_at]
    exact .inl ⟨.inr k,rfl⟩
  have d : ∀ l,l< i → pull (g k) (Z u x l)∈B := by
    intro l h
    rw [show Z u x l=SigmaGenericPair.variableAt u (fun n => x n l) from rfl,pull_at]
    exact .inr ⟨toLex (k,l),Prod.Lex.right _ h,rfl⟩
  specialize z c d
  change pull (g k) (SigmaGenericPair.variableAt u (fun n => a n i)) *
    pull (g k) (SigmaGenericPair.variableAt u (fun n => x n i))^2 ∈ cl B at z
  rw [pull_at,pull_at] at z
  exact z
end

#print axioms place_inj
#print axioms rows_count
#print axioms reindex
#print axioms transfer
end
end SigmaTall
