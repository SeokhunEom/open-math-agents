import SigmaGaleDecode

/-! A broad value remains broad at any single label sufficient to read it. -/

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
open SigmaOrbit (boundedHeight)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
variable {B₀ : ℕ → ℝ}
open Polynomial
variable {F : Type} [Field F] [CharZero F]
open SigmaPlace (place nat_place prime_nz table_mem fall_mem fall_table)
open SigmaSpin (Vanishes)
open SigmaTables (ringAt)
open SigmaPitch (due earnings)
open SigmaRank (unit_nat)
open ArithmeticJacobian
variable {q b r₀ : ℕ → ℕ} {D₀ : Derivation ℚ (U u) (U u)}
open SigmaReef (Triples)
open SigmaDune (Outside)
variable {y z₀ c₀ x t₀ : ℕ → ℕ}

lemma broad_label (b₀ : Broad u V x) (e : Small u V a x) : Broad u V a := by
  intro k A p
  obtain ⟨B,q₀,m⟩ := e ((k+1)*2)
  let W n := (A n).biUnion (B n)
  have w : ∀ᶠ n in atTop,(W n).card^(k*2+1+1)≤ n^(k*2+1) := by
    filter_upwards [p,q₀] with n d t
    let L := (A n).sup (fun j => (B n j).card)
    have r : L^((k+1)*2)≤ n := by
      rcases (A n).eq_empty_or_nonempty with v|v
      · simp [L,v]
      obtain ⟨j,_,c⟩ := exists_mem_eq_sup _ v (fun j => (B n j).card)
      unfold L
      rw [c]
      exact t j
    have h : (W n).card≤(A n).card*L :=
      card_biUnion_le_card_mul _ _ _ (fun _ j => le_sup (f:=fun s => (B n s).card) j)
    rw [show k*2+1+1=(k+1)*2 by omega,pow_succ n]
    refine (Nat.pow_le_pow_left h _).trans ?_
    rw [mul_pow,pow_mul (A n).card,pow_mul n]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left d _) r
  filter_upwards [b₀ _ W w,m] with i h j using fun v => h (mem_biUnion.mpr ⟨_,v,j⟩)

lemma seed (p : ∀ᶠ i in u,0< a i) (h : boundedHeight l (rate V) (N u a))
    (w : Broad u V x) (e : N u x∈base l a) : Seed l a :=
  ⟨p,h,broad_label w (readable e)⟩

#print axioms broad_label
#print axioms seed
end
end SigmaGale
