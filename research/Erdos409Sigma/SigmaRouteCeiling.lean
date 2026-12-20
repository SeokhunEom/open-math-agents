import SigmaRouteChain

/-! Use the recurrence bound with separate height and minimum prime parameters. -/

namespace SigmaRoute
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

open SigmaStride (Recurs window budget reject)

theorem ceiling (u : 0< h) (p : period (d+1)*h+1 ≤ n)
    (r : Recurs d h m a q) (z : Chain n B m a q)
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
    obtain ⟨a,q,_,_,_,_,x⟩ := z.1 i (j.trans w)
    exact ⟨(Nat.le_mul_of_pos_right _ (pow_pos q.pos _)).trans x,
      (Nat.le_self_pow (by decide : 2≠0) _).trans ((Nat.le_mul_of_pos_left _ a.pos).trans x)⟩
  · intro i j
    obtain ⟨a,q,_,_,f,g,_⟩ := z.1 i (j.trans t)
    exact ⟨a,q,p.trans_lt f,p.trans_lt g⟩
  exact fun i j => z.2 _ (j.trans_le t)

#print axioms ceiling
end
end SigmaRoute
