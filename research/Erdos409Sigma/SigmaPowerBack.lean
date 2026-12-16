import SigmaPowerColumn
import SigmaLatticeAll

/-! Enumerate all predecessor pairs by the divisors of one more than the state. -/

namespace SigmaPowerStarts
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaPairTarget (unique_pair)
open SigmaPowerFamily (Family Bound)
variable {d m N X T b k i j L : ℕ} {a q r c : ℕ → ℕ}
variable {Q A : ℕ → ℕ → ℕ} {S : Finset ℕ}

def back (N y : ℕ) := (min y (N^5)+1).divisors.image fun c =>
  (Nat.sqrt ((min y (N^5)+1)/c-1),c-1)

lemma back_mem {x z y : ℕ} (g : y≤N^5) (e : y+1=(z+1)*(x^2+x+1)) :
    (x,z)∈back N y := by
  unfold back
  rw [min_eq_left g]
  refine mem_image.mpr ⟨z+1,Nat.mem_divisors.mpr ⟨⟨_,e⟩,by omega⟩,?_⟩
  rw [e,Nat.mul_div_cancel_left _ (Nat.succ_pos z),Nat.add_sub_cancel,Nat.add_sub_cancel,
    Nat.sqrt_add_eq' _ (show x≤x+x by omega)]

lemma back_card (k : ℕ) (p : 0<k) :
    ∀ᶠ N : ℕ in atTop, ∀ y,(back N y).card^k≤N := by
  filter_upwards [SigmaLattice.divisors 6 k p,eventually_ge_atTop 2] with N z h
  intro y
  apply (Nat.pow_le_pow_left (Finset.card_image_le (s:=(min y (N^5)+1).divisors)
    (f:=fun c => (Nat.sqrt ((min y (N^5)+1)/c-1),c-1))) _).trans
  apply z
  have b : N^5<N^6 := Nat.pow_lt_pow_right h (by decide)
  omega

def prev (N d j : ℕ) := (col N d (j+1)).biUnion (back N)

lemma prev_mem (p : Chain N 6 a q) (h : (a 0*q 0^2)^(20*d)≤N^(3*(20*d)+1))
    (u : j<6) : (q j,a j)∈prev N d j :=
  mem_biUnion.mpr ⟨_,mem_col p h u,back_mem (p.1 _ u).2.2.2.2.2.2.2 (p.2 j u)⟩

lemma prev_bound (v : ∀ᶠ N : ℕ in atTop,(col N d (j+1)).card^(k+1)≤N^k) :
    ∀ᶠ N : ℕ in atTop,(prev N d j).card^(2*k+1+1)≤N^(2*k+1) := by
  filter_upwards [v,back_card (2*(k+1)) (by omega)] with N t u
  exact SigmaPairTarget.union_bound (back N) t u

lemma down (u : j<6) (v : ∀ᶠ N : ℕ in atTop,(col N d (j+1)).card^(k+1)≤N^k) :
    ∀ᶠ N : ℕ in atTop,(col N d j).card^(2*k+1+1)≤N^(2*k+1) := by
  filter_upwards [prev_bound v] with N t
  have b : col N d j ⊆ (prev N d j).image (fun x => x.2*x.1^2) := by
    intro y hy
    obtain ⟨a,q,p,g,rfl⟩ := (mem_filter.mp hy).2
    exact mem_image.mpr ⟨_,prev_mem p g u,rfl⟩
  exact (Nat.pow_le_pow_left ((card_le_card b).trans card_image_le) _).trans t

#print axioms back_mem
#print axioms back_card
#print axioms prev_mem
#print axioms prev_bound
#print axioms down
end
end SigmaPowerStarts
