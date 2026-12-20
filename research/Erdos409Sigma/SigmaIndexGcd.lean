import SigmaPadUniversal

/-! The gcd of determinants of bounded witnesses increases by divisibility. -/

namespace SigmaIndex
noncomputable section
open Filter Finset Module Matrix SigmaProbes SigmaMinor
open scoped Classical Matrix
variable {p m n k B : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {x y a : I → ℚ} {M : Matrix I I ℚ} {H : Matrix I I ℤ}
variable {S T : (I → ℚ) → Prop} {u v : I → ℤ} {d g : ℕ} {r t : ℚ}


def ok (B : ℕ) (S : (I → ℚ) → Prop) (H : Matrix I I ℤ) :=
  (∀ i j,(H i j).natAbs ≤ B) ∧ ∀ i,S ((mat H).row i)

def values (B : ℕ) (S : (I → ℚ) → Prop) :=
  (range (cap I B+1)).filter fun n => ∃ H,ok B S H ∧ H.det.natAbs=n

def index (B : ℕ) (S : (I → ℚ) → Prop) := (values B S).gcd id

lemma mem (v : ok B S H) : H.det.natAbs∈values B S :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (SigmaMinor.height v.1)),H,v,rfl⟩

lemma divides (v : ok B S H) : index B S ∣ H.det.natAbs := gcd_dvd (mem v)

lemma greatest (v : ∀ H,ok B S H → d ∣ H.det.natAbs) : d ∣ index B S := by
  apply Finset.dvd_gcd
  intro n h
  obtain ⟨H,t,rfl⟩ := (mem_filter.mp h).2
  exact v H t

theorem limits (v : Rich B S) : 0< index B S ∧ index B S ≤ cap I B := by
  obtain ⟨H,t,h,a⟩ := v
  have m := divides (H:=H) (B:=B) (S:=S) ⟨h,a⟩
  have e := Int.natAbs_pos.mpr t
  exact ⟨Nat.pos_of_dvd_of_pos m e,(Nat.le_of_dvd e m).trans (SigmaMinor.height h)⟩

lemma mono (B : ℕ) (v : ∀ x,T x → S x) : index B S ∣ index B T :=
  greatest fun _ t => divides ⟨t.1,fun i => v _ (t.2 i)⟩

#print axioms mem
#print axioms divides
#print axioms greatest
#print axioms limits
#print axioms mono
end
end SigmaIndex
