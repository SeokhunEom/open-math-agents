import SigmaQuarticTheorem
import SigmaPhalaropeAll

/-! The surviving cubic case on prime chains with small affine links. -/

/- On a sufficiently long affine prime chain every lifted cofactor is cubic. -/

namespace SigmaQuarticBand
noncomputable section
open Polynomial
open SigmaPetrel (Point)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
open SigmaRazorbill (Related)
variable {N K k n i j a q D E : ℕ}
variable {R : ℤ} {s : ℕ → ℚ} {T : ℕ → ℚ[X]} {A Y : ℕ → ℕ}

theorem degree :
    ∃ J : ℕ, 2≤ J ∧ ∀ {N k n : ℕ} {A Y : ℕ → ℕ} {R : ℤ} {s : ℕ → ℚ} {T : ℕ → ℚ[X]},
      k≤ n → Quintic N n A Y → R^2048 ≤ N →
      Track k R (fun i => Y i) (fun i => A i) T s → J≤ k → ∀ i≤ k, (T i).natDegree=3 := by
  obtain ⟨J,b⟩ := SigmaQuartic.bound
  refine ⟨max 2 J,le_max_left ..,?_⟩
  intro N k n A Y R s T h p e w l i r
  rw [w.degree r]
  have t := w.lower (le_of_max_le_left l)
  have u := w.upper (Nat.zero_le k)
  by_contra z
  have a : (T 0).natDegree=2 := by omega
  obtain ⟨L,X,_,v,_⟩ := SigmaPhalarope.lifted h p e w a
  exact (b v).not_ge (le_of_max_le_right l)

#print axioms degree

end
end SigmaQuarticBand

/- The threshold is independent of the allowable coefficient height. A single interior deficit forces an edge without any small affine relation. -/

namespace SigmaQuarticBand
noncomputable section
open Polynomial
open SigmaPetrel (Point)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
open SigmaRazorbill (Related)
variable {N K k n i j a q D E : ℕ}
variable {R : ℤ} {s : ℕ → ℚ} {T : ℕ → ℚ[X]} {A Y : ℕ → ℕ}

theorem deficit : ∃ J : ℕ, 4≤ J ∧ ∀ {N K D : ℕ} {A Y : ℕ → ℕ},
    Quintic N K A Y → 8≤ D → D^2048 ≤ N →
    (∀ i< K,Related D (Y i) (Y (i+1))) →
    J ≤ K → ∀ i,i+2≤ K → Y i^3 < D^600*A i := by
  obtain ⟨J,u,v⟩ := degree
  refine ⟨J+2,by omega,?_⟩
  intro N K D A Y p g b c l i a
  obtain ⟨k,rfl⟩ : ∃ k, K=k+2 := ⟨K-2,by omega⟩
  have hq : (D:ℤ)^2048≤ N := by exact_mod_cast b
  let _ : Nonempty Change := ⟨⟨0,0,0⟩⟩
  choose! links d using fun i (y : i< k+2) => (c i y).get g
  obtain ⟨T,w⟩ := (p.toPath (by exact_mod_cast g : 8 ≤ (D:ℤ)) hq d).lift
  have z := v (by omega) p hq w (by omega) 0 (Nat.zero_le _)
  by_contra! t
  have h := w.margin (show i≤ k by omega) (by exact_mod_cast t)
  omega

set_option exponentiation.threshold 5000 in
theorem band : ∃ J : ℕ, 4≤ J ∧ ∀ {N K D : ℕ} {A Y : ℕ → ℕ},
    Quintic N K A Y → 8≤ D → D^2048 ≤ N →
    (∀ i< K,Related D (Y i) (Y (i+1))) →
    J ≤ K → ∀ i,i+2≤ K → N^5 < D^600*(A i*Y i^2) ∧ Y i < D^120*N := by
  obtain ⟨J,e,v⟩ := deficit
  refine ⟨J,e,?_⟩
  intro N K D A Y p g b c a i l
  have t := v p g b c a i l
  obtain ⟨_,pr,_,_,_,_,q,f⟩ := p.1 i (by omega)
  have k : Y i^5 < D^600*(A i*Y i^2) := by
    rw [show (5:ℕ)=3+2 by decide,pow_add,←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right t (pow_pos pr.pos 2)
  refine ⟨(Nat.pow_lt_pow_left q (by decide : (5:ℕ)≠0)).trans k,?_⟩
  by_contra! h
  have d := Nat.pow_le_pow_left h 5
  rw [mul_pow,←pow_mul] at d
  exact k.not_ge ((Nat.mul_le_mul_left _ f).trans d)

#print axioms deficit
#print axioms band

end
end SigmaQuarticBand
