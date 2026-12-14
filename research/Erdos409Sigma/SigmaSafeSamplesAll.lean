import SigmaLocalShapeAll

/-! If an integer shift takes a value from above one to at most one, a real root of the polynomial minus one lies near the original node. -/

namespace SigmaSafeSamples
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}

def realPoly (P : ℚ[X]) : ℝ[X] := P.map (Rat.castHom ℝ)-C 1

lemma real_value (P : ℚ[X]) (x : ℤ) :
    (realPoly P).eval (x:ℝ)=((P.eval (x:ℚ):ℚ):ℝ)-1 := by
  simp [realPoly]

lemma real_degree (P : ℚ[X]) : (realPoly P).natDegree=P.natDegree := by
  rw [realPoly,natDegree_sub_C,natDegree_map_eq_of_injective (Rat.castHom ℝ).injective]

lemma crossing {U : ℝ[X]} (a : 0< U.eval (x:ℝ)) (b : U.eval (y:ℝ)≤0) :
    ∃ w : ℝ,w∈U.roots ∧ min x y≤⌊w⌋ ∧ ⌊w⌋≤ max x y := by
  have u : U≠0 := by intro z;rw [z,eval_zero] at a;exact a.false
  rcases le_total x y with k|k
  · obtain ⟨w,⟨j,h⟩,r⟩ := intermediate_value_Icc' (by exact_mod_cast k : (x:ℝ)≤ y)
      U.continuous.continuousOn (show (0:ℝ)∈Set.Icc (U.eval (y:ℝ)) (U.eval (x:ℝ)) from ⟨b,a.le⟩)
    have z := Int.floor_le_floor h
    rw [Int.floor_intCast] at z
    exact ⟨w,(mem_roots u).mpr r,(min_le_left _ _).trans (Int.le_floor.mpr j),
      z.trans (le_max_right _ _)⟩
  obtain ⟨w,⟨j,h⟩,r⟩ := intermediate_value_Icc (by exact_mod_cast k : (y:ℝ)≤ x)
    U.continuous.continuousOn (show (0:ℝ)∈Set.Icc (U.eval (y:ℝ)) (U.eval (x:ℝ)) from ⟨b,a.le⟩)
  have z := Int.floor_le_floor h
  rw [Int.floor_intCast] at z
  exact ⟨w,(mem_roots u).mpr r,(min_le_right _ _).trans (Int.le_floor.mpr j),
    z.trans (le_max_left _ _)⟩

#print axioms real_value
#print axioms real_degree
#print axioms crossing
end
end SigmaSafeSamples

/-! Each real root accounts for at most 2R+1 starting inputs. This also covers shifts to negative integers. -/

namespace SigmaSafeSamples
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}

def window (R : ℕ) (w : ℝ) : Finset ℕ :=
  (Icc (⌊w⌋-(R:ℤ)) (⌊w⌋+R)).image Int.toNat

def bad (P : ℚ[X]) (R : ℕ) := (realPoly P).roots.toFinset.biUnion (window R)

lemma window_card (w : ℝ) (R : ℕ) : (window R w).card≤2*R+1 := by
  apply card_image_le.trans
  rw [Int.card_Icc]
  omega

lemma bad_card (P : ℚ[X]) (R : ℕ) : (bad P R).card≤ P.natDegree*(2*R+1) := by
  have k := (Multiset.toFinset_card_le (realPoly P).roots).trans (card_roots' _)
  rw [real_degree] at k
  exact (card_biUnion_le_card_mul _ _ _ (fun w _ => window_card w R)).trans
    (Nat.mul_le_mul_right _ k)

theorem safe (e : 1< P.eval (t:ℚ)) (h : t∉bad P R) (l : z.natAbs≤ R) :
    1< P.eval ((t+z:ℤ):ℚ) := by
  by_contra! y
  have a : 0<(realPoly P).eval ((t:ℤ):ℝ) := by
    rw [real_value,Int.cast_natCast,sub_pos];exact_mod_cast e
  have b : (realPoly P).eval ((t+z:ℤ):ℝ)≤0 := by
    rw [real_value,sub_nonpos];exact_mod_cast y
  obtain ⟨w,j,x,v⟩ := crossing a b
  exact h (mem_biUnion.mpr ⟨w,Multiset.mem_toFinset.mpr j,
    mem_image.mpr ⟨(t:ℤ),mem_Icc.mpr (by omega),by simp⟩⟩)

#print axioms window_card
#print axioms bad_card
#print axioms safe
end
end SigmaSafeSamples

/-! Take one union over the two coordinates and the prefix. The allowed shifts are simultaneous for a single input. -/

namespace SigmaSafeSamples
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}

def avoid (Z : ℕ → Frame) (H R : ℕ) : Finset ℕ :=
  (range (H+1)).biUnion (fun i => bad (Z i).1 R ∪ bad (Z i).2 R)

def Safe (Z : ℕ → Frame) (H t R : ℕ) :=
  ∀ i≤ H,∀ z : ℤ,z.natAbs≤ R →
    1<(Z i).1.eval ((t+z:ℤ):ℚ) ∧ 1<(Z i).2.eval ((t+z:ℤ):ℚ)

def Sample (N K : ℕ) (Z : ℕ → Frame) (t : ℕ) :=
  ∀ i≤ K,∃ q a : ℕ,Row N q a ∧ Record (Z i) t q a

lemma avoid_card (w : Regular K Z) (l : m≤ K) (R : ℕ) :
    (avoid Z m R).card≤(m+1)*(4*(2*R+1)) := by
  apply le_trans (card_biUnion_le_card_mul _ _ (4*(2*R+1)) _)
  · rw [card_range]
  intro i hi
  have h := w.good i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans l)
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (bad_card _ _) (bad_card _ _)).trans
  rw [←add_mul]
  apply Nat.mul_le_mul_right
  rcases h with h|h <;> omega

lemma avoiding (s : Sample N K Z t) (l : m≤ K) (b : t∉avoid Z m R) :
    Safe Z m t R := by
  intro i hi z hz
  have p : t∉bad (Z i).1 R ∪ bad (Z i).2 R :=
    fun h => b (mem_biUnion.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),h⟩)
  obtain ⟨q,a,r,c,d⟩ := s i (hi.trans l)
  refine ⟨safe ?_ (fun h => p (mem_union_left _ h)) hz,
    safe ?_ (fun h => p (mem_union_right _ h)) hz⟩
  · rw [c]
    exact_mod_cast r.primeQ.one_lt
  rw [d]
  exact_mod_cast r.primeA.one_lt

#print axioms avoid_card
#print axioms avoiding
end
end SigmaSafeSamples

/-! Choose one input that stays positive on the whole translated window. The cardinal estimate has fixed exponents independent of coefficients. -/

namespace SigmaSafeSamples
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}

lemma size_bound (y : 2≤ B) :
    (B^62+1)*(4*(2*B^140+1))< B^250 := by
  have z : 0< B := by omega
  have r : B^62+1≤ B^63 := by
    have q : 0< B^62 := by positivity
    exact (show B^62+1≤2*B^62 by omega).trans
      ((Nat.mul_le_mul_right _ y).trans_eq (pow_succ' B 62).symm)
  have p : 4*(2*B^140+1)≤ B^144 := by
    have q : 0< B^140 := by positivity
    rw [show (144:ℕ)=4+140 by decide,pow_add]
    exact (show 4*(2*B^140+1)≤2^4*B^140 by omega).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left y _))
  exact (Nat.mul_le_mul r p).trans_lt (by
    rw [←pow_add]
    exact pow_lt_pow_right₀ (by omega : 1< B) (by decide))

theorem simultaneous (w : Regular K Z) (y : 2≤ B) (l : B^62≤ K)
    (a : ∀ t∈T,Sample N K Z t) (c : B^250≤ T.card) :
    ∃ t∈T,Sample N K Z t ∧ Safe Z (B^62) t (B^140) := by
  have u := (avoid_card w l (B^140)).trans_lt ((size_bound y).trans_le c)
  obtain ⟨t,m,v⟩ := exists_mem_notMem_of_card_lt_card u
  exact ⟨t,m,a t m,avoiding (a t m) l v⟩

#print axioms size_bound
#print axioms simultaneous
end
end SigmaSafeSamples
