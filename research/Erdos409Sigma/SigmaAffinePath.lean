import SigmaAffineSamples

/-! Tracks of rational polynomials and affine links on integer samples. No list of slopes is required for this lift. -/

namespace SigmaAffineLift
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}
variable {P Q T V W : ℤ[X]}
variable {f g : Fin 4 → ℤ}
variable {e h : Change}
open Change
set_option exponentiation.threshold 5000
variable {t w : ℚ}
variable {A B : ℚ[X]} {l' : ℚ}
variable {D : ℚ[X]} {m n : ℚ}
variable {K i j : ℕ} {U V' : ℕ → ℤ} {L : ℕ → Change} {F : ℕ → ℚ[X]} {G : ℕ → ℚ}

structure Path (K : ℕ) (R : ℤ) (U V : ℕ → ℤ) (L : ℕ → Change) : Prop where
  sample : ∀ i ≤ K,Sample R (U i) (V i)
  link : ∀ i < K,Link (L i) R (U i) (U (i+1))
  row : ∀ i < K,Row (U i) (V i) (U (i+1)) (V (i+1))

structure Track (K : ℕ) (R : ℤ) (U V : ℕ → ℤ) (F : ℕ → ℚ[X]) (G : ℕ → ℚ) : Prop where
  sample : ∀ i ≤ K,Sample R (U i) (V i)
  chart : ∀ i ≤ K,∃ x f,Model R (U i) (V i) x f ∧ F i=graph x f
  ne : ∀ i < K,G i ≠ 0
  fits : ∀ i < K,Matches (F i) (F (i+1)) (U i) (U (i+1)) (G i)

lemma Path.at_index (h : Path (K+2) R U V' L) (v : i ≤ K) :
    ∃ x f, Model R (U i) (V' i) x f := by
  have z := h.sample i (by omega)
  have y := h.sample (i+1) (by omega)
  have w := h.sample (i+2) (by omega)
  apply witness (h.link i (by omega)) (h.link (i+1) (by omega)) (h.row _ (by omega))
    (h.row _ (by omega)) z.base _ _ _ z.top (z.coprime y w)
  · exact le_trans (by decide) y.base3
  · exact le_trans (by decide) w.base3
  exact le_trans (by decide) z.coef3

theorem Path.lift (h : Path (K+2) R U V' L) :
    ∃ F,Track K R U V' F (fun i => (L i).slope) := by
  choose! x f d using fun i (hi : i ≤ K) => h.at_index hi
  refine ⟨fun i => graph (x i) (f i),fun i _ => h.sample i (by omega),
    fun i hi => ⟨_,_,d i hi,rfl⟩,fun i _ => (h.link i (by omega)).ne,?_⟩
  intro i hi
  exact matching (h.link i (by omega)) (d i hi.le) (d (i+1) hi)
    (h.row i (by omega)) (h.sample i (by omega)).base

#print axioms Path.at_index
#print axioms Path.lift
end
end SigmaAffineLift
