import SigmaPitchExcess

/-! Each fixed rational expression pulls back into the appropriate earlier field. -/

namespace SigmaPitch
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
open SigmaCargo (earlier move)

open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a d y b : ℕ → (Step width) → ℕ}
variable {modes : Step width → Option ℚ}

def repeatMode (m : ℕ) (modes : Step width → Option ℚ) (i : Rows width m) :=
  modes (ofLex i).2

lemma transfer
    {F : U u → U u → U u → Option ℚ → U u}
    {G : U v → U v → U v → Option ℚ → U v}
    (hf : ∀ φ : U u →+* U v,∀ x a d j,φ (F x a d j)=G (φ x) (φ a) (φ d) j)
    {T : Set (U u)} (g : ∀ j,Tendsto (p j) v u)
    (e : ∀ j,∀ t∈T,pull (g j) t ∈ Hull (Z v s))
    (t : earlier T (SigmaUltralog.N u r) (Z u x) (facts F modes x a d)) (j : Rows width m) :
    facts G (repeatMode m modes) (array p x) (array p a) (array p d) j ∈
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
  have g₁ : ∀ l,l< i → pull (g k) (Z u x l)∈B := by
    intro l h
    rw [show Z u x l=SigmaGenericPair.variableAt u (fun n => x n l) from rfl,pull_at]
    exact .inr ⟨toLex (k,l),Prod.Lex.right _ h,rfl⟩
  specialize z c g₁
  have step (a : ℕ → Step width → ℕ) :
      pull (g k) (Z u a i)=Z v (array p a) (toLex (k,i)) := by
    rw [show Z u a i=SigmaGenericPair.variableAt u (fun n => a n i) from rfl,pull_at]
    rfl
  unfold facts at z
  rw [hf,step,step,step] at z
  exact z

#print axioms repeatMode
#print axioms transfer
end
end SigmaPitch
