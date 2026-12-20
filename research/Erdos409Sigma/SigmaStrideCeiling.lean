import SigmaStrideProject
import SigmaStrideCycle

/-! An explicit bound in terms of the order, stride and box for a prime chain with a recurrence. -/

namespace SigmaStride
noncomputable section
open Finset Module Polynomial
open scoped Classical
open SigmaRecurrence
open SigmaTranslatedPrime (state phi Large Cycle)
open SigmaProbes (form combine compose)
open SigmaForecast (Duo Vec readAt)
open SigmaRepeat (applyRows Pattern)
variable {d p m n k r i j h L B : ℕ} {I : Type}
variable {a q : ℕ → ℕ} {c : Fin (d+1) → ℚ}
variable {f : ℕ → Duo I} {C : I → Vec I} {z : Vec I}

def window (d h B : ℕ) := span (d+1) h+tests (d+1)*width (d+1) B
def budget (d h B : ℕ) := period (d+1)*h+(window d h B+d)*h+window d h B

theorem ceiling (u : 0<h) (p : period (d+1)*h+1 ≤ n)
    (r : Recurs d h m a q) (z : SigmaSieve.Chain n m a q) (b : n^5≤B)
    (v : (width (d+1) B*B+1)^(d+1)<2^width (d+1) B) :
    m < budget d h B := by
  by_contra! e
  unfold budget at e
  let L := window d h B
  have t : L ≤ m := (Nat.le_add_left _ _).trans e
  have w : period (d+1)*h+(L+d)*h ≤ m := (Nat.le_add_right _ _).trans e
  obtain ⟨c,y⟩ := r
  refine reject u (Nat.le_add_right _ _) (Nat.le_add_left _ _) v ?_ ?_ ?_ (y L w)
  · intro i j
    obtain ⟨a,q,_,_,_,_,_,x⟩ := z.1 i (j.trans w)
    exact ⟨(Nat.le_mul_of_pos_right _ (pow_pos q.pos _)).trans (x.trans b),
      (Nat.le_self_pow (by decide : 2≠0) _).trans ((Nat.le_mul_of_pos_left _ a.pos).trans (x.trans b))⟩
  · intro i j
    obtain ⟨a,q,_,_,_,f,g,_⟩ := z.1 i (j.trans t)
    exact ⟨a,q,p.trans_lt f,p.trans_lt g⟩
  exact fun i j => z.2 _ (j.trans_le t)

#print axioms ceiling
end
end SigmaStride
