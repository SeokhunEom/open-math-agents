import SigmaCargoBudget
import SigmaTallIndependence

/-! Pull an auxiliary multiplier into the earlier field of the ordered copies. -/

namespace SigmaCargo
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
open SigmaTall (Step Slot Rows items array start independent reindex history triangular transfer
  Sample Samples Choice Accounts index exists_rows)
variable {width w : ℕ}
open SigmaTri (cl prior contained zero shared)

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}

variable [LinearOrder I] {R : H → F} {X a : I → F} {D : H ⊕ I → Derivation ℚ F F}

lemma included (p : ∀ i,a i ∈ cl (prior R X i)) (i) :
    a i∈Hull (Sum.elim R X) := by
  have t : cl (prior R X i) ≤ Hull (Sum.elim R X) := by
    apply acl_mono
    apply adjoin.mono
    rintro _ (⟨j,rfl⟩|⟨j,_,rfl⟩)
    · exact ⟨.inl j,rfl⟩
    exact ⟨.inr j,rfl⟩
  exact t (p i)

lemma constant (ax : Coordinates (Sum.elim R X) D)
    (p : ∀ i,a i ∈ cl (prior R X i)) (i j : I) (o : j ≤ i) :
    D (.inr i) (a j)=0 := by
  apply deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp (p j))
  rintro _ (⟨k,rfl⟩|⟨k,h,rfl⟩)
  · simpa only [Sum.elim_inl,reduceCtorEq,↓reduceIte] using ax.dual (.inr i) (.inl k)
  have e : i ≠ k := (lt_of_lt_of_le h o).ne'
  simpa only [Sum.elim_inr,Sum.inr.injEq,e,↓reduceIte] using ax.dual (.inr i) (.inr k)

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

def earlier (T : Set F) (r : F) (x a : (Step width) → F) :=
  ∀ i,a i∈cl (history T r x i)

lemma move {T : Set F} {r : F} {x a : (Step width) → F} (t : earlier T r x a)
    (φ : F →+* E) (i) (B : Set E) (w : ∀ c∈T,φ c∈cl B)
    (b : φ r∈B) (q : ∀ j,j< i → φ (x j)∈B) :
    φ (a i)∈cl B := by
  have z : φ (a i) ∈ cl (φ.toRatAlgHom '' history T r x i) := by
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

lemma transport {T : Set (U u)} (g : ∀ j,Tendsto (p j) v u)
    (e : ∀ j,∀ t∈T,pull (g j) t ∈ Hull (Z v s))
    (t : earlier T (SigmaUltralog.N u r) (Z u x) (Z u a)) (j : Rows width m) :
    Z v (array p a) j ∈
      cl (prior (Z v (start p s r)) (Z v (array p x)) j) := by
  obtain ⟨⟨k,i⟩,rfl⟩ := toLex.surjective j
  let B := prior (Z v (start p s r)) (Z v (array p x)) (toLex (k,i))
  have w : Hull (Z v s) ≤ cl B := by
    apply acl_mono
    apply adjoin.mono
    rintro _ ⟨b,rfl⟩
    exact .inl ⟨.inl b,rfl⟩
  have z := move t (pull (g k)) i B (fun c h => w (e k _ h))
  have c : pull (g k) (SigmaUltralog.N u r) ∈ B := by
    rw [show SigmaUltralog.N u r=SigmaGenericPair.variableAt u r from rfl,pull_at]
    exact .inl ⟨.inr k,rfl⟩
  have d : ∀ l,l< i → pull (g k) (Z u x l)∈B := by
    intro l h
    rw [show Z u x l=SigmaGenericPair.variableAt u (fun n => x n l) from rfl,pull_at]
    exact .inr ⟨toLex (k,l),Prod.Lex.right _ h,rfl⟩
  specialize z c d
  change pull (g k) (SigmaGenericPair.variableAt u (fun n => a n i)) ∈ cl B at z
  rw [pull_at] at z
  exact z
end

#print axioms included
#print axioms constant
#print axioms move
#print axioms transport
end
end SigmaCargo
