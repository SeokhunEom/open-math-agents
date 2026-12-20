import SigmaCantoPaper

/-! The shift-invariant rational coefficients of polynomial height form a subfield. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R Price place)
open SigmaTone (ht inflate ht_add ht_mul ht_inv ht_neg seq)
open SigmaChord (Chain Returns Slot view)
variable {v : Ultrafilter ℕ} {a q h τ N P : ℕ → ℕ} {i j k m r d L : ℕ}
variable {F G : ℕ → ℚ} {x y : R v}

def Fixed (τ : ℕ → ℕ) (F : ℕ → ℚ) := ∀ n,F (τ n)=F n

def Mild (v : Ultrafilter ℕ) (N : ℕ → ℕ) (F : ℕ → ℚ) :=
  ∃ d : ℕ,∀ᶠ n in v,ht (F n) ≤ N n^d

lemma Mild.add (w : Tendsto N v atTop) (f : Mild v N F) (g : Mild v N G) :
    Mild v N (F+G) := by
  obtain ⟨i,u⟩ := f
  obtain ⟨j,z⟩ := g
  refine ⟨1+i+j,?_⟩
  filter_upwards [u,z,w.eventually (eventually_ge_atTop inflate)] with n p q r
  rw [Pi.add_apply,pow_add,pow_add,pow_one]
  exact (ht_add _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul r p) q)

lemma Mild.mul (f : Mild v N F) (g : Mild v N G) : Mild v N (F*G) := by
  obtain ⟨i,u⟩ := f
  obtain ⟨j,z⟩ := g
  refine ⟨i+j,?_⟩
  filter_upwards [u,z] with n p q
  rw [Pi.mul_apply,pow_add]
  exact (ht_mul _ _).trans (Nat.mul_le_mul p q)

def ground (w : Tendsto N v atTop) (τ : ℕ → ℕ) : Subfield (R v) where
  carrier := {x | ∃ F : ℕ → ℚ, Fixed τ F ∧ Mild v N F ∧ (F:R v)=x}
  zero_mem' := ⟨0,fun _ => rfl,⟨0,.of_forall fun _ => by simp [ht]⟩,rfl⟩
  one_mem' := ⟨1,fun _ => rfl,⟨0,.of_forall fun _ => by simp [ht]⟩,rfl⟩
  add_mem' := by
    rintro _ _ ⟨F,h,t,rfl⟩ ⟨G,j,k,rfl⟩
    exact ⟨F+G,fun n => by simp [h n,j n],t.add w k,Germ.coe_add _ _⟩
  mul_mem' := by
    rintro _ _ ⟨F,h,t,rfl⟩ ⟨G,j,k,rfl⟩
    exact ⟨F*G,fun n => by simp [h n,j n],t.mul k,Germ.coe_mul _ _⟩
  neg_mem' := by
    rintro _ ⟨F,h,⟨d,s⟩,rfl⟩
    exact ⟨-F,fun n => by simp [h n],⟨d,by simpa only [Pi.neg_apply,ht_neg] using s⟩,Germ.coe_neg _⟩
  inv_mem' := by
    rintro _ ⟨F,h,⟨d,s⟩,rfl⟩
    exact ⟨F⁻¹,fun n => by simp [h n],⟨d,by simpa only [Pi.inv_apply,ht_inv] using s⟩,Germ.coe_inv _⟩

end
end SigmaHelm

/-! A linear retraction preserves every affine evaluation internal to the coefficient field. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R Price place)
open SigmaTone (ht inflate ht_add ht_mul ht_inv ht_neg seq)
open SigmaChord (Chain Returns Slot view)
variable {v : Ultrafilter ℕ} {a q h τ N P : ℕ → ℕ} {i j k m r d L : ℕ}
variable {F G : ℕ → ℚ} {x y : R v}
variable {I : Type} [Fintype I] {w : Tendsto N v atTop}
local notation "D" => ground w τ

lemma retract {K : Type} [Field K] (B : Subfield K) :
    ∃ p : K →ₗ[B] B,∀ x : B,p x=x := by
  obtain ⟨p,t⟩ := (Algebra.linearMap B K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective B K))
  exact ⟨p,fun x => LinearMap.congr_fun t x⟩

lemma fix {K : Type} [Field K] {B : Subfield K} {p : K →ₗ[B] B} (g : ∀ x : B,p x=x)
    (y : K) (k : y∈B) : (p y:K)=y := congrArg Subtype.val (g ⟨y,k⟩)

lemma restrict {K : Type} [Field K] {B : Subfield K} {p : K →ₗ[B] B}
    (g : ∀ x : B,p x=x) (c z : I → K) (y : K) (a : ∀ i,z i∈B) (b : y∈B)
    (h : ∑ i,c i*z i=y) : ∑ i,(p (c i):K)*z i=y := by
  have f (i : I) : (p (c i*z i):K)=(p (c i):K)*z i := by
    let x : B := ⟨z i,a i⟩
    have e : c i*z i=x • c i := by rw [Subfield.smul_def,smul_eq_mul,mul_comm]
    rw [e,map_smul,smul_eq_mul,Subfield.coe_mul,mul_comm]
  simp_rw [←f]
  change ∑ i,B.subtype (p (c i*z i))=y
  rw [←map_sum,←map_sum,h]
  exact fix g y b

omit [Fintype I] in
lemma choose_reps (c : I → D) :
    ∃ f : ℕ → I → ℚ,(∀ i,Fixed τ (fun n => f n i)) ∧
      ∀ i,((fun n => f n i):R v)=(c i:R v) := by
  choose f a _ b using fun i => (c i).property
  exact ⟨fun n i => f i n,a,b⟩

end
end SigmaHelm

/-! Select a missed evaluation using only invariant data. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R Price place)
open SigmaTone (ht inflate ht_add ht_mul ht_inv ht_neg seq)
open SigmaChord (Chain Returns Slot view)
variable {v : Ultrafilter ℕ} {a q h τ N P : ℕ → ℕ} {i j k m r d L : ℕ}
variable {F G : ℕ → ℚ} {x y : R v}
variable {I : Type} [Fintype I] {w : Tendsto N v atTop}
local notation "D" => ground w τ
variable {c b : ℕ → I → ℚ}
open SigmaPipe (value)

def agrees (M d : ℕ) (c b : I → ℚ) :=
  ∀ z : I → ℕ,(∀ i,z i≤ M^d) → ∀ y : ℕ,y≤ M^d → value c z=y → value b z=y

lemma witness (g : ∀ n,N (τ n)=N n) (l : ∀ n,c (τ n)=c n) (h : ∀ n,b (τ n)=b n)
    (p : ∀ᶠ n in v,¬agrees (N n) d (c n) (b n)) :
    ∃ (z : ℕ → I → ℕ) (y : ℕ → ℕ),(∀ n,z (τ n)=z n) ∧ (∀ n,y (τ n)=y n) ∧
      ∀ᶠ n in v,(∀ i,z n i≤ N n^d) ∧ y n≤ N n^d ∧
        value (c n) (z n)=y n ∧ value (b n) (z n)≠y n := by
  have t (M : ℕ) (c b : I → ℚ) : ∃ (z : I → ℕ) (y : ℕ),¬agrees M d c b →
      (∀ i,z i≤ M^d) ∧ y≤ M^d ∧ value c z=y ∧ value b z≠y := by
    by_cases s : agrees M d c b
    · exact ⟨0,0,fun e => (e s).elim⟩
    unfold agrees at s
    push Not at s
    obtain ⟨z,f,y,r,u,j⟩ := s
    exact ⟨z,y,fun _ => ⟨f,r,u,j⟩⟩
  choose z y e using t
  exact ⟨fun n => z (N n) (c n) (b n),fun n => y (N n) (c n) (b n),
    fun n => by simp only [g,l,h],fun n => by simp only [g,l,h],p.mono fun n => e _ _ _⟩

lemma nat_mem (w : Tendsto N v atTop) (g : ∀ n,a (τ n)=a n) (t : ∀ᶠ n in v,a n≤ N n^d) :
    ((fun n => (a n:ℚ)):R v)∈ground w τ := by
  refine ⟨_,fun n => ?_,⟨d,?_⟩,rfl⟩
  · simp [g]
  filter_upwards [t,w.eventually (eventually_ge_atTop 1)] with n p z
  simp [ht,p,one_le_pow₀ z]

end
end SigmaHelm

/-! Projection leaves every successful evaluation unchanged on one large set. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R Price place)
open SigmaTone (ht inflate ht_add ht_mul ht_inv ht_neg seq)
open SigmaChord (Chain Returns Slot view)
variable {v : Ultrafilter ℕ} {a q h τ N P : ℕ → ℕ} {i j k m r d L : ℕ}
variable {F G : ℕ → ℚ} {x y : R v}
variable {I : Type} [Fintype I] {w : Tendsto N v atTop}
local notation "D" => ground w τ
variable {c b : ℕ → I → ℚ}
open SigmaPipe (value)

def col (v : Ultrafilter ℕ) (c : ℕ → I → ℚ) (i : I) := ((fun n => c n i) : R v)

lemma value_iff (z : ℕ → I → ℕ) (y : ℕ → ℕ) :
    (∀ᶠ n in v,value (c n) (z n)=y n) ↔
      ∑ i,col v c i*((fun n => (z n i:ℚ)):R v)=((fun n => (y n:ℚ)):R v) := by
  have a : (fun n => value (c n) (z n))=∑ i,(fun n => c n i)*(fun n => (z n i:ℚ)) := by
    funext n
    simp only [value,SigmaHarp.dot,Finset.sum_apply,Pi.mul_apply]
  change ((fun n => value (c n) (z n)) =ᶠ[v] (fun n => (y n:ℚ))) ↔ _
  rw [←Germ.coe_eq,a,Germ.coe_sum]
  simp only [Germ.coe_mul,col]

theorem project (w : Tendsto N v atTop) (g : ∀ n,N (τ n)=N n)
    (l : ∀ n,c (τ n)=c n) (d : ℕ) :
    ∃ b : ℕ → I → ℚ,(∀ n,b (τ n)=b n) ∧ (∀ i,col v b i∈ground w τ) ∧
      ∀ᶠ n in v,agrees (N n) d (c n) (b n) := by
  obtain ⟨p,e⟩ := retract (ground w τ)
  obtain ⟨b,f,t⟩ := choose_reps (fun i => p (col v c i))
  have a (n : ℕ) : b (τ n)=b n := funext fun i => f i n
  have r (i : I) : col v b i=(p (col v c i):R v) := t i
  refine ⟨b,a,fun i => by rw [r]; exact Subtype.property _,?_⟩
  by_contra u
  obtain ⟨z,y,h,k,s⟩ := witness g l a (Ultrafilter.eventually_not.mpr u)
  have z₀ (i : I) : ((fun n => (z n i:ℚ)):R v)∈ground w τ :=
    nat_mem (a:=fun n => z n i) (d:=d) w (fun n => congrFun (h n) i)
      (s.mono fun n m => m.1 i)
  have y₀ : ((fun n => (y n:ℚ)):R v)∈ground w τ := nat_mem (d:=d) w k (s.mono fun n m => m.2.1)
  have h₀ := (value_iff (c:=c) z y).mp (s.mono fun _ h => h.2.2.1)
  have r₀ := restrict e (col v c) _ _ z₀ y₀ h₀
  simp_rw [←r] at r₀
  obtain ⟨n,u,v⟩ := (s.and ((value_iff z y).mpr r₀)).exists
  exact u.2.2.2 v

end
end SigmaHelm

/-! Every large prime factor of an invariant bounded integer belongs to the coefficient field. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R Price place)
open SigmaTone (ht inflate ht_add ht_mul ht_inv ht_neg seq)
open SigmaChord (Chain Returns Slot view)
variable {v : Ultrafilter ℕ} {a q h τ N P : ℕ → ℕ} {i j k m r d L : ℕ}
variable {F G : ℕ → ℚ} {x y : R v}
open SigmaTone (ofNat)
open SigmaCanto (Free Spot)
variable {w : Tendsto N v atTop}

lemma factor (w : Tendsto N v atTop) (g : ∀ n,N (τ n)=N n)
    (s : ∀ᶠ n in v,(P n).Prime ∧ N n< P n)
    (f : ∀ n,a (τ n)=a n)
    (h : ∀ᶠ n in v,0< a n ∧ a n≤ N n^d ∧ P n ∣ a n) :
    ofNat v P∈ground w τ := by
  induction d generalizing a with
  | zero =>
    obtain ⟨n,⟨p,_⟩,u,t,r⟩ := (s.and h).exists
    rw [pow_zero] at t
    exact (p.one_lt.not_ge ((Nat.le_of_dvd u r).trans t)).elim
  | succ d ih =>
    have c (M A : ℕ) : ∃ p : ℕ,(∃ t : ℕ,t.Prime ∧ M< t ∧ t ∣ A) →
        p.Prime ∧ M< p ∧ p ∣ A := by
      by_cases e : ∃ t : ℕ,t.Prime ∧ M< t ∧ t ∣ A
      · exact ⟨_,fun _ => e.choose_spec⟩
      exact ⟨0,fun t => (e t).elim⟩
    choose pick y using c
    let q := fun n => pick (N n) (a n)
    have b (n) : q (τ n)=q n := by simp only [q,f,g]
    have l : ∀ᶠ n in v,(q n).Prime ∧ N n< q n ∧ q n ∣ a n :=
      (s.and h).mono fun n e => y _ _ ⟨_,e.1.1,e.1.2,e.2.2.2⟩
    by_cases e : ∀ᶠ n in v,P n=q n
    · have i : ofNat v P=ofNat v q := Germ.coe_eq.mpr (e.mono fun _ t => by simp only [t])
      rw [i]
      exact nat_mem w b ((l.and h).mono fun n t =>
        (Nat.le_of_dvd t.2.1 t.1.2.2).trans t.2.2.1)
    apply ih (a:=fun n => a n/q n) (fun n => by simp only [f,b])
    filter_upwards [s,l,h,Ultrafilter.eventually_not.mpr e] with n u v r t
    have z := Nat.mul_div_cancel' v.2.2
    refine ⟨Nat.div_pos (Nat.le_of_dvd r.1 v.2.2) v.1.pos,?_,?_⟩
    · apply Nat.le_of_mul_le_mul_left _ v.1.pos
      rw [z]
      exact r.2.1.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ v.2.1.le)
    have y := r.2.2
    rw [←z] at y
    exact (u.1.dvd_mul.mp y).resolve_left fun a => t ((Nat.prime_dvd_prime_iff_eq u.1 v.1).mp a)

end
end SigmaHelm

/-! At a varying large prime every nonzero invariant coefficient is a unit. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R Price place)
open SigmaTone (ht inflate ht_add ht_mul ht_inv ht_neg seq)
open SigmaChord (Chain Returns Slot view)
variable {v : Ultrafilter ℕ} {a q h τ N P : ℕ → ℕ} {i j k m r d L : ℕ}
variable {F G : ℕ → ℚ} {x y : R v}
open SigmaTone (ofNat)
open SigmaCanto (Free Spot)
variable {w : Tendsto N v atTop}

lemma coprime (g : ∀ n,N (τ n)=N n) (s : ∀ᶠ n in v,(P n).Prime ∧ N n< P n)
    (x : ofNat v P∉ground w τ) (f : ∀ n,a (τ n)=a n)
    (h : ∀ᶠ n in v,0< a n ∧ a n≤ N n^d) : ∀ᶠ n in v,¬P n ∣ a n := by
  apply Ultrafilter.eventually_not.mpr
  exact fun u => x (factor w g s f ((h.and u).mono fun _ t => ⟨t.1.1,t.1.2,t.2⟩))

lemma unit (g : ∀ n,N (τ n)=N n) (s : ∀ᶠ n in v,(P n).Prime ∧ N n< P n)
    (x : ofNat v P∉ground w τ) (e : ∀ᶠ n in v,(P n).Prime)
    (z : ground w τ) (z₀ : z≠0) : (place v e).v z=1 := by
  obtain ⟨F,h,⟨d,l⟩,t⟩ := z.property
  have r : (F:R v)≠0 := by rw [t]; exact fun a => z₀ (Subtype.ext a)
  have u := coprime (a:=fun n => (F n).num.natAbs) (d:=d) g s x
    (fun n => by simp only [h n]) ((l.and (SigmaTone.ne_of_germ r)).mono fun n p =>
      ⟨Int.natAbs_pos.mpr (by simpa using p.2),(le_max_left _ _).trans p.1⟩)
  have b := coprime (a:=fun n => (F n).den) (d:=d) g s x
    (fun n => by simp only [h n]) (l.mono fun n p =>
      ⟨(F n).den_pos,(le_max_right _ _).trans p⟩)
  rw [←t,SigmaReed.place_coe]
  apply Germ.coe_eq.mpr
  filter_upwards [u,b,e] with n a p r
  have : Fact (P n).Prime := ⟨r⟩
  change padicNorm (P n) (F n)=1
  conv_lhs => arg 2; rw [←Rat.num_div_den (F n)]
  rw [padicNorm.div,(padicNorm.int_eq_one_iff _).mpr (by rwa [Int.natCast_dvd]),
    (padicNorm.nat_eq_one_iff _).mpr p,div_one]

end
end SigmaHelm

/-! The value of a prime is the largest possible value strictly below one. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R Price place)
open SigmaTone (ht inflate ht_add ht_mul ht_inv ht_neg seq)
open SigmaChord (Chain Returns Slot view)
variable {v : Ultrafilter ℕ} {a q h τ N P : ℕ → ℕ} {i j k m r d L : ℕ}
variable {F G : ℕ → ℚ} {x y : R v}
open SigmaTone (ofNat)
open SigmaCanto (Free Spot)
variable {w : Tendsto N v atTop}

lemma rat_gap {p : ℕ} (g : p.Prime) {r : ℚ} (z : padicNorm p r<1) :
    padicNorm p r≤ padicNorm p p := by
  by_cases n : r=0
  · rw [n,padicNorm.zero]
    exact padicNorm.nonneg _
  have b : 1<(p:ℚ) := by exact_mod_cast g.one_lt
  rw [padicNorm.eq_zpow_of_nonzero n] at z ⊢
  rw [←zpow_zero (p:ℚ),zpow_lt_zpow_iff_right₀ b] at z
  rw [padicNorm.padicNorm_p g.one_lt,←zpow_neg_one,zpow_le_zpow_iff_right₀ b]
  omega

lemma gap (g : ∀ᶠ n in v,(P n).Prime) (u : R v) (h : (place v g).v u < 1) :
    (place v g).v u ≤ (place v g).v (ofNat v P) := by
  induction u using Germ.inductionOn with | _ f =>
  rw [SigmaReed.place_coe,←Germ.coe_one] at h
  apply (Germ.coe_le (f:=fun n => padicNorm (P n) (f n)) (g:=fun n => padicNorm (P n) (P n))).mpr
  filter_upwards [g,Germ.coe_lt.mp h] with n p u
  exact rat_gap p u

lemma low (g : ∀ᶠ n in v,(P n).Prime) : (place v g).v (ofNat v P)<1 := by
  apply (Germ.coe_lt (f:=fun n => padicNorm (P n) (P n)) (g:=fun _ => (1:ℚ))).mpr
  exact g.mono fun n p => padicNorm.padicNorm_p_lt_one p.one_lt

end
end SigmaHelm

/-! The observed cofactor of a free pair supplies the valuation certificate. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R Price place)
open SigmaTone (ht inflate ht_add ht_mul ht_inv ht_neg seq)
open SigmaChord (Chain Returns Slot view)
variable {v : Ultrafilter ℕ} {a q h τ N P : ℕ → ℕ} {i j k m r d L : ℕ}
variable {F G : ℕ → ℚ} {x y : R v}
open SigmaTone (ofNat)
open SigmaCanto (Free Spot)
variable {w : Tendsto N v atTop}

lemma not_member {K : Subfield (R v)} (h : Free K x y) : x∉K := by
  intro e
  have g : algebraMap K (R v) (⟨x,e⟩ : K)=x := rfl
  have t := h 1 0 (-(⟨x,e⟩ : K)) (by simp [SigmaCanto.mix,g])
  exact one_ne_zero t.1

lemma distinct {K : Subfield (R v)} (h : Free K x y) : x≠y := by
  intro e
  have t := h 1 (-1) 0 (by simp [SigmaCanto.mix,e])
  exact one_ne_zero t.1

lemma observed (g : ∀ n,N (τ n)=N n) (s : ∀ᶠ n in v,(P n).Prime ∧ N n< P n)
    (t : ∀ᶠ n in v,(q n).Prime) (f : Free (ground w τ) (ofNat v P) (ofNat v q)) :
    Nonempty (Spot (ground w τ) (ofNat v P) (ofNat v q)) := by
  have a := s.mono fun _ z => z.1
  have u : ∀ᶠ n in v,P n≠q n := by
    apply Ultrafilter.eventually_not.mpr
    exact fun p => distinct f (Germ.coe_eq.mpr (p.mono fun n r => by simp only [r]))
  have e : ofNat v P≠0 := fun z => not_member f (by rw [z];exact Subfield.zero_mem _)
  refine ⟨place v a,unit g s (not_member f) a,?_,(place v a).pos e,low a,gap a⟩
  apply (Germ.coe_eq (f:=fun n => padicNorm (P n) (q n)) (g:=fun _ => 1)).mpr
  filter_upwards [a,t,u] with n y z p
  have : Fact (P n).Prime := ⟨y⟩
  have : Fact (q n).Prime := ⟨z⟩
  exact padicNorm.padicNorm_of_prime_of_ne p

end
end SigmaHelm

/-! Specialize a polynomial over the coefficient field by invariant evaluators. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R Price place)
open SigmaTone (ht inflate ht_add ht_mul ht_inv ht_neg seq)
open SigmaChord (Chain Returns Slot view)
variable {v : Ultrafilter ℕ} {a q h τ N P : ℕ → ℕ} {i j k m r d L : ℕ}
variable {F G : ℕ → ℚ} {x y : R v}
open SigmaTone (ofNat)
open SigmaCanto (Free Spot)
variable {w : Tendsto N v atTop}
open Polynomial
local notation "D" => ground w τ

lemma specialize (p : D[X]) :
    ∃ E : ℕ → ℚ → ℚ,(∀ n,E (τ n)=E n) ∧
      ∀ t : ℕ → ℚ,((fun n => E n (t n)):R v)=aeval (t:R v) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨E,s,h⟩ := hp
    obtain ⟨G,u,j⟩ := hq
    refine ⟨fun n x => E n x+G n x,fun n => by simp only [s,u],fun t => ?_⟩
    rw [map_add,←h,←j]
    rfl
  | monomial i a =>
    obtain ⟨F,g,_,h⟩ := a.property
    refine ⟨fun n x => F n*x^i,fun n => by simp only [g n],fun t => ?_⟩
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
    change _=(a:R v)*(t:R v)^i
    rw [←h,←Germ.coe_pow,←Germ.coe_mul]
    rfl

lemma moving (g : Returns v τ) (x : ℕ → ℕ → ℚ)
    (s : ∀ i m n,x i (τ^[m] n)=x (i+m) n)
    (u : Function.Injective (fun i => (x i:R v))) (i : ℕ) :
    Transcendental D (x i:R v) := by
  rintro ⟨p,y,b⟩
  obtain ⟨E,f,z⟩ := specialize p
  rw [←z,←Germ.coe_zero,Germ.coe_eq] at b
  have a : {m : ℕ | aeval (x m:R v) p=0}.Finite := (SigmaCanto.finite_zeros y).preimage u.injOn
  obtain ⟨M,k⟩ := a.bddAbove
  obtain ⟨l,t,r⟩ := SigmaPipe.far g (fun n => E n (x i n)=0) b M
  have e (n) : E (τ^[l] n)=E n := by
    clear t r
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply',f,ih]
  have c : i+l≤ M := by
    apply k
    change aeval (x (i+l):R v) p=0
    rw [←z,←Germ.coe_zero,Germ.coe_eq]
    exact r.mono fun n h => by simpa only [e,s,Pi.zero_apply] using h
  omega

end
end SigmaHelm

/-! Strict increase makes every sampled state transcendental over the invariant field. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R Price place)
open SigmaTone (ht inflate ht_add ht_mul ht_inv ht_neg seq)
open SigmaChord (Chain Returns Slot view)
variable {v : Ultrafilter ℕ} {a q h τ N P : ℕ → ℕ} {i j k m r d L : ℕ}
variable {F G : ℕ → ℚ} {x y : R v}
open SigmaTone (ofNat)
open SigmaCanto (Free Spot)
variable {w : Tendsto N v atTop}
open SigmaCanto (Flow frame frame_le form Split Row)
local notation "A" => seq v (view τ a)
local notation "Q" => seq v (view τ q)

lemma pos {X : ℕ → ℕ → ℕ} (c : SigmaTone.Track v N d X) (i : ℕ) :
    0< seq v X i := by
  apply (Germ.coe_pos (f:=fun n => (X n i:ℚ))).mpr
  exact (c i).mono fun _ h => Nat.cast_pos.mpr h.1.pos

lemma step (c : Chain v N τ a q d) (i : ℕ) :
    form (A i) (Q i) 1=A (i+1)*Q (i+1)^2 := by
  unfold form
  linear_combination -(SigmaTone.link c.step i)

lemma rises (c : Chain v N τ a q d) : StrictMono (fun i => A i*Q i^2) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have u := pos c.left i
  have g := pos c.right i
  have l := SigmaTone.link c.step i
  change A i*Q i^2 < A (i+1)*Q (i+1)^2
  linarith only [l,u,g,mul_pos u g,sq_nonneg (Q i)]

lemma transcend (c : Chain v N τ a q d) (r : Returns v τ) (i : ℕ) :
    Transcendental (ground c.tend τ) (A i*Q i^2) := by
  let x := fun i n => (view τ a n i:ℚ)*(view τ q n i:ℚ)^2
  have p (i : ℕ) : (x i:R v)=A i*Q i^2 := by
    rw [SigmaTone.seq,SigmaTone.seq,ofNat,ofNat,←Germ.coe_pow,←Germ.coe_mul]
    rfl
  rw [←p]
  apply moving r x
  · intro i m n
    simp only [x,SigmaChord.add_view]
  intro j k e
  apply (rises c).injective
  exact (p j).symm.trans (e.trans (p k))

end
end SigmaHelm

/-! An affine rule on the current pair is a row over the invariant field. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R Price place)
open SigmaTone (ht inflate ht_add ht_mul ht_inv ht_neg seq)
open SigmaChord (Chain Returns Slot view)
variable {v : Ultrafilter ℕ} {a q h τ N P : ℕ → ℕ} {i j k m r d L : ℕ}
variable {F G : ℕ → ℚ} {x y : R v}
open SigmaTone (ofNat)
open SigmaCanto (Free Spot)
variable {w : Tendsto N v atTop}
open SigmaCanto (Flow frame frame_le form Split Row)
local notation "A" => seq v (view τ a)
local notation "Q" => seq v (view τ q)
open SigmaPipe (row coeff Hit)
variable {B : Subfield (R v)} {Z Y : Fin j → Slot 1 → R v}

def coordinates {c : Slot 1 → R v} (s : ∀ i,c i∈B) : Row B :=
  (⟨c (some (0,true)),s _⟩,⟨c (some (0,false)),s _⟩,⟨c none,s _⟩)

lemma read {c : Slot 1 → R v} (s : ∀ i,c i∈B) (i : ℕ) :
    SigmaCanto.read (A i) (Q i) (coordinates s)=row c A Q i := by
  change SigmaCanto.mix _ _ _ (A i) (Q i) 1=_
  rw [row,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_unique,Fintype.sum_bool]
  change c (some (0,true))*A i+c (some (0,false))*Q i+c none*1=_
  simp [SigmaPipe.input]
  ring

def Rules (Z Y : Fin j → Slot 1 → R v) (U T : ℕ → R v) :=
  ∀ i,∃ t : Fin j,U (i+1)=row (Z t) U T i ∧ T (i+1)=row (Y t) U T i

lemma flow (c : Chain v N τ a q d) (g : ∀ n,N (τ n)=N n)
    (s : ∀ t i,Z t i∈ground c.tend τ) (w : ∀ t i,Y t i∈ground c.tend τ)
    (e : Rules Z Y A Q) : Flow (ground c.tend τ) A Q := by
  refine ⟨?_,?_,?_⟩
  · intro i j h
    change form _ _ _=form _ _ _ at h
    rw [step c,step c] at h
    exact Nat.add_right_cancel ((rises c).injective h)
  · apply antitone_nat_of_succ_le
    intro i
    obtain ⟨t,a₀,b₀⟩ := e i
    apply frame_le.mpr
    rw [a₀,b₀,←read (s t),←read (w t)]
    exact ⟨SigmaCanto.read_mem _ _ _,SigmaCanto.read_mem _ _ _,(SigmaCanto.entries _ _ _ _).2.2⟩
  intro i f
  exact observed g ((c.left i).mono fun _ p => ⟨p.1,p.2.1⟩) ((c.right i).mono fun _ p => p.1) f

end
end SigmaHelm

/-! The ratios between observed and predicted bases form a finite set. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R Price place)
open SigmaTone (ht inflate ht_add ht_mul ht_inv ht_neg seq)
open SigmaChord (Chain Returns Slot view)
variable {v : Ultrafilter ℕ} {a q h τ N P : ℕ → ℕ} {i j k m r d L : ℕ}
variable {F G : ℕ → ℚ} {x y : R v}
open SigmaTone (ofNat)
open SigmaCanto (Free Spot)
variable {w : Tendsto N v atTop}
open SigmaCanto (Flow frame frame_le form Split Row)
local notation "A" => seq v (view τ a)
local notation "Q" => seq v (view τ q)
open SigmaPipe (row coeff Hit)
variable {B : Subfield (R v)} {Z Y : Fin j → Slot 1 → R v}

def Candidates (Z Y : Fin j → Slot 1 → R v) (U T : ℕ → R v) (S : Set (R v)) :=
  ∀ i (t : Fin j),U (i+1)*T (i+1)^2=row (Z t) U T i*row (Y t) U T i^2 →
    T (i+1)/row (Y t) U T i∈S

theorem candidates (c : Chain v N τ a q d) (g : ∀ n,N (τ n)=N n) (r : Returns v τ)
    (s : ∀ t i,Z t i∈ground c.tend τ) (w : ∀ t i,Y t i∈ground c.tend τ)
    (e : Rules Z Y A Q) :
    ∃ S : Set (R v),S.Finite ∧ Candidates Z Y A Q S := by
  have u := flow c g s w e
  refine ⟨_,u.menu (fun t => coordinates (w t)) (fun t => coordinates (s t)),?_⟩
  intro i t h
  obtain ⟨k,h₁,h₂⟩ := e i
  refine Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨t,i,?_,?_,?_,?_⟩⟩
  · have b := (pos c.left (i+1)).ne'
    have y := (pos c.right (i+1)).ne'
    have x : row (Z t) A Q i*row (Y t) A Q i^2≠0 :=
      h ▸ (mul_ne_zero b (pow_ne_zero 2 y))
    refine ⟨transcend c r i,?_,?_,?_,?_,?_,?_⟩
    · rwa [read,←h₂]
    · rwa [read,←h₁]
    · rw [read]
      exact fun g => x (by rw [g,zero_pow (by decide),mul_zero])
    · rw [read]
      exact fun g => x (by rw [g,zero_mul])
    · rw [read,read,←h₁,←h₂,step c]
    rw [read,read,step c,h]
  · rw [read,←h₁]
  · rw [read,←h₂]
  rw [SigmaCanto.quotient,read,read,←h₂]

end
end SigmaHelm

/-! One small prime per ratio suffices, with three available as a default. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R Price place)
open SigmaTone (ht inflate ht_add ht_mul ht_inv ht_neg seq)
open SigmaChord (Chain Returns Slot view)
variable {v : Ultrafilter ℕ} {a q h τ N P : ℕ → ℕ} {i j k m r d L : ℕ}
variable {F G : ℕ → ℚ} {x y : R v}
open SigmaTone (ofNat)
open SigmaCanto (Free Spot)
variable {w : Tendsto N v atTop}
open SigmaCanto (Flow frame frame_le form Split Row)
local notation "A" => seq v (view τ a)
local notation "Q" => seq v (view τ q)
open SigmaPipe (row coeff Hit)
variable {B : Subfield (R v)} {Z Y : Fin j → Slot 1 → R v}
open SigmaReed (gauge)
open SigmaPipe (Below Tested)
open SigmaMast (Near Light)
variable {S : Set (R v)} {D : Fin k → ℕ → ℕ}

def Tests (v : Ultrafilter ℕ) (N : ℕ → ℕ) (D : Fin k → ℕ → ℕ) (S : Set (R v)) :=
  (∀ i,Below v N (D i)) ∧
    ∀ r∈S,(∀ i,gauge (D i) r=1) → ∀ P,Below v N P → gauge P r=1

lemma tests (c : Chain v N τ a q d) (e : S.Finite) :
    ∃ k,∃ D : Fin k → ℕ → ℕ, Tests v N D S := by
  have t (r : S) : ∃ P,Below v N P ∧
      (gauge P (r:R v)=1 → ∀ q,Below v N q → gauge q (r:R v)=1) := by
    by_cases h : ∀ q,Below v N q → gauge q (r:R v)=1
    · exact ⟨_,(SigmaPipe.three c).1,fun _ => h⟩
    push Not at h
    obtain ⟨P,l,w⟩ := h
    exact ⟨P,l,fun x => (w x).elim⟩
  choose p h g using t
  let := e.fintype
  let b := Fintype.equivFin S
  refine ⟨_,p ∘ b.symm,fun i => h _,fun r s u => g ⟨r,s⟩ ?_⟩
  simpa only [Function.comp_apply,b.symm_apply_apply] using u (b ⟨r,s⟩)

lemma measured {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p : Price K} {x y a q : K} (b : p.v a=1) (h : p.v q=1) (u : x*y^2=a*q^2) :
    (p.v x≤1 ∧ p.v y≤1) ↔ p.v (q/y)=1 := by
  have g := congrArg p.v u
  simp only [sq,p.mul,b,h,one_mul] at g
  rw [p.div,h,one_div,inv_eq_one]
  constructor
  · rintro ⟨x₀,y₀⟩
    apply y₀.antisymm
    rw [←g]
    exact (mul_le_of_le_one_left (mul_nonneg (p.nn _) (p.nn _)) x₀).trans
      (mul_le_of_le_one_right (p.nn _) y₀)
  intro l
  rw [l,mul_one,mul_one] at g
  exact ⟨g.le,l.le⟩

end
end SigmaHelm

/-! The finite tests enforce integrality at every prime by the common denominator bound. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R Price place)
open SigmaTone (ht inflate ht_add ht_mul ht_inv ht_neg seq)
open SigmaChord (Chain Returns Slot view)
variable {v : Ultrafilter ℕ} {a q h τ N P : ℕ → ℕ} {i j k m r d L : ℕ}
variable {F G : ℕ → ℚ} {x y : R v}
open SigmaTone (ofNat)
open SigmaCanto (Free Spot)
variable {w : Tendsto N v atTop}
open SigmaCanto (Flow frame frame_le form Split Row)
local notation "A" => seq v (view τ a)
local notation "Q" => seq v (view τ q)
open SigmaPipe (row coeff Hit)
variable {B : Subfield (R v)} {Z Y : Fin j → Slot 1 → R v}
open SigmaReed (gauge)
open SigmaPipe (Below Tested)
open SigmaMast (Near Light)
variable {S : Set (R v)} {D : Fin k → ℕ → ℕ}

def IntegralBelow (N : ℕ → ℕ) (x : R v) := ∀ P,Below v N P → gauge P x ≤ 1

lemma Tests.all (c : Chain v N τ a q d) (s : Tests v N D S)
    (t : Tested D x y) (r : Q i/y∈S) (e : x*y^2=A i*Q i^2) :
    IntegralBelow N x ∧ IntegralBelow N y := by
  have m (P) (g : Below v N P) :
      (gauge P x≤1 ∧ gauge P y≤1) ↔ gauge P (Q i/y)=1 := by
    have a := SigmaPipe.at_place c g (g.mono fun _ p => p.1) i
    exact measured (p:=place v (g.mono fun _ p => p.1)) a.1 a.2 e
  have l := s.2 _ r (fun j => (m _ (s.1 j)).mp (t.1 j))
  exact ⟨fun P h => ((m P h).mpr (l P h)).1,fun P h => ((m P h).mpr (l P h)).2⟩

lemma IntegralBelow.whole (w : IntegralBelow N (F:R v)) (h : Near N 1 (F:R v)) :
    ∀ᶠ n in v,∃ z : ℤ,(z:ℚ)=F n := by
  have u : ∀ᶠ n in v,∀ p : ℕ,p.Prime → p≤ N n → padicNorm p (F n)≤1 := by
    by_contra e
    have b (n : ℕ) : ∃ p : ℕ,(∃ q : ℕ,q.Prime ∧ q≤ N n ∧ 1< padicNorm q (F n)) →
        p.Prime ∧ p≤ N n ∧ 1< padicNorm p (F n) := by
      by_cases y : ∃ q : ℕ,q.Prime ∧ q≤ N n ∧ 1< padicNorm q (F n)
      · exact ⟨_,fun _ => y.choose_spec⟩
      exact ⟨0,fun x => (y x).elim⟩
    choose p l using b
    have r := (Ultrafilter.eventually_not.mpr e).mono fun n t =>
      l n (by push Not at t;exact t)
    have v₀ := w p (r.mono fun _ s => ⟨s.1,s.2.1⟩)
    have z := (Germ.coe_le (f:=fun n => padicNorm (p n) (F n)) (g:=fun _ => 1)).mp v₀
    obtain ⟨n,g,j⟩ := (r.and z).exists
    exact g.2.2.not_ge j
  filter_upwards [u,h.short] with n t g
  apply SigmaHarp.integer
  intro p e
  rw [Padic.eq_padicNorm]
  have m : padicNorm p (F n) ≤ 1 := by
    rcases le_total p (N n) with l|l
    · exact t p e.out l
    exact g.safe (by simpa only [pow_one] using l)
  exact_mod_cast m

end
end SigmaHelm

/-! Recover both observed primes at a step from a finite set of tests. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R Price place)
open SigmaTone (ht inflate ht_add ht_mul ht_inv ht_neg seq)
open SigmaChord (Chain Returns Slot view)
variable {v : Ultrafilter ℕ} {a q h τ N P : ℕ → ℕ} {i j k m r d L : ℕ}
variable {F G : ℕ → ℚ} {x y : R v}
open SigmaTone (ofNat)
open SigmaCanto (Free Spot)
variable {w : Tendsto N v atTop}
open SigmaCanto (Flow frame frame_le form Split Row)
local notation "A" => seq v (view τ a)
local notation "Q" => seq v (view τ q)
open SigmaPipe (row coeff Hit)
variable {B : Subfield (R v)} {Z Y : Fin j → Slot 1 → R v}
open SigmaReed (gauge)
open SigmaPipe (Below Tested)
open SigmaMast (Near Light)
variable {S : Set (R v)} {D : Fin k → ℕ → ℕ}

lemma identify (c : Chain v N τ a q d)
    (s : Tests v N D S) (t : Tested D x y) (r : Q i/y∈S) (e : x*y^2=A i*Q i^2)
    (h : Near N 1 x) (g : Near N 1 y)
    (b : |x|< seq v (SigmaChord.X τ a q) i) : x=A i ∧ y=Q i := by
  induction x using Germ.inductionOn with | _ f =>
  induction y using Germ.inductionOn with | _ w =>
  obtain ⟨u,l⟩ := s.all c t r e
  have p := (Germ.coe_eq (f:=fun n => f n*w n^2)
    (g:=fun n => (view τ a n i:ℚ)*(view τ q n i:ℚ)^2)).mp e
  rw [SigmaMast.abs_coe] at b
  have z := (Germ.coe_lt (g:=fun n => ((SigmaChord.X τ a q n i):ℚ))).mp b
  have k : ∀ᶠ n in v,f n=(view τ a n i:ℚ) ∧ w n=(view τ q n i:ℚ) := by
    filter_upwards [u.whole h,l.whole g,p,z,SigmaPipe.tested t,c.left i,c.right i,c.rem i]
      with n x₀ y₀ p₀ z₀ m j o v₀
    obtain ⟨a₀,u₀⟩ := x₀
    obtain ⟨q₀,l₀⟩ := y₀
    have a₁ := m.2
    rw [←u₀,←l₀] at p₀ ⊢
    rw [←u₀,SigmaChord.X,Nat.cast_mul,Nat.cast_pow] at z₀
    rw [←l₀,show (q₀:ℚ)+1=((q₀+1:ℤ):ℚ) by push_cast;rfl] at a₁
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have r₀ := (padicNorm.int_lt_one_iff (p:=3) _).mp a₁
    have z₁ : q₀%3=2 := by norm_num at r₀;omega
    obtain ⟨a₂,q₂⟩ := SigmaChord.recover j.1 o.1 v₀ p₀ z₁ z₀
    exact ⟨by exact_mod_cast a₂,by exact_mod_cast q₂⟩
  exact ⟨Germ.coe_eq.mpr (k.mono fun _ e => e.1),Germ.coe_eq.mpr (k.mono fun _ e => e.2)⟩

end
end SigmaHelm

/-! After the first pair every prediction agrees with the observed translated chain. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R Price place)
open SigmaTone (ht inflate ht_add ht_mul ht_inv ht_neg seq)
open SigmaChord (Chain Returns Slot view)
variable {v : Ultrafilter ℕ} {a q h τ N P : ℕ → ℕ} {i j k m r d L : ℕ}
variable {F G : ℕ → ℚ} {x y : R v}
open SigmaTone (ofNat)
open SigmaCanto (Free Spot)
variable {w : Tendsto N v atTop}
open SigmaCanto (Flow frame frame_le form Split Row)
local notation "A" => seq v (view τ a)
local notation "Q" => seq v (view τ q)
open SigmaPipe (row coeff Hit)
variable {B : Subfield (R v)} {Z Y : Fin j → Slot 1 → R v}
open SigmaReed (gauge)
open SigmaPipe (Below Tested)
open SigmaMast (Near Light)
variable {S : Set (R v)} {D : Fin k → ℕ → ℕ}
open SigmaPipe (Slice Follows Cubic Echo)
variable {z : ℕ → Fin j}

theorem follow (c : Chain v N τ a q d) (s : Tests v N D S)
    (p : Candidates Z Y A Q S) {f g : ℕ → R v} (e : Cubic f g)
    (l : Follows (Z ∘ z) (Y ∘ z) f g) (b : f 0=A m ∧ g 0=Q m)
    (t : ∀ i,Tested D (f i) (g i)) (u : Light N 1 f) (y : Light N 1 g)
    (a₀ : ∀ i,|f i|< seq v (SigmaChord.X τ a q) (i+m)) :
    ∀ i,f i=A (i+m) ∧ g i=Q (i+m) := by
  have r : Cubic A Q := SigmaTone.link c.step
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases i with _|i
    · simpa only [zero_add] using b
    have v := SigmaPipe.product (m:=m) r e (Nat.succ_pos i) ih
    apply identify c s (t _) _ v (u.near _) (y.near _) (a₀ _)
    have h := (l i).1.trans (SigmaPipe.row_shift i m _ ih)
    have w := (l i).2.trans (SigmaPipe.row_shift i m _ ih)
    rw [h,w,add_right_comm i 1 m] at v
    rw [w,add_right_comm i 1 m]
    exact p _ (z i) v.symm

end
end SigmaHelm

/-! One finite collection of local tests applies to the whole slice. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R Price place)
open SigmaTone (ht inflate ht_add ht_mul ht_inv ht_neg seq)
open SigmaChord (Chain Returns Slot view)
variable {v : Ultrafilter ℕ} {a q h τ N P : ℕ → ℕ} {i j k m r d L : ℕ}
variable {F G : ℕ → ℚ} {x y : R v}
open SigmaTone (ofNat)
open SigmaCanto (Free Spot)
variable {w : Tendsto N v atTop}
open SigmaCanto (Flow frame frame_le form Split Row)
local notation "A" => seq v (view τ a)
local notation "Q" => seq v (view τ q)
open SigmaPipe (row coeff Hit)
variable {B : Subfield (R v)} {Z Y : Fin j → Slot 1 → R v}
open SigmaReed (gauge)
open SigmaPipe (Below Tested)
open SigmaMast (Near Light)
variable {S : Set (R v)} {D : Fin k → ℕ → ℕ}
open SigmaPipe (Slice Follows Cubic Echo)
variable {z : ℕ → Fin j}
open SigmaMast (light ready whole)
open SigmaTone (hull)
open SigmaPipe (cubic slice sampled)
variable {U T : Fin j → ℕ → Slot 1 → ℚ} {u : Ultrafilter ℕ}

theorem realize {V : Submodule (R v) (ℕ → R v)} [FiniteDimensional (R v) V]
    {f g : ℕ → ℕ → R v}
    (s : Slice u h (coeff v ∘ U ∘ z) (coeff v ∘ T ∘ z) A Q V f g)
    (c : Chain v N τ a q d) (t : Tests v N D S)
    (p : Candidates (coeff v ∘ U) (coeff v ∘ T) A Q S) :
    ∀ᶠ n in u,∀ i,f i n=A (i+h n) ∧ g i n=Q (i+h n) := by
  have l : Cubic A Q := SigmaTone.link c.step
  have b := cubic V f g s.one s.span (s.cubes l)
  have x := light c.tend V (fun i => (s.span i).1)
    (ready (h:=h) c.left fun i => (s.matchAt i).mono fun _ a => a.1) 1
  have y := light c.tend V (fun i => (s.span i).2)
    (ready (h:=h) c.right fun i => (s.matchAt i).mono fun _ a => a.2) 1
  filter_upwards [s.pass c t.1,b,s.matchAt 0,x,y,whole c s] with n v₀ q₀ r p₀ s₀ t₀
  exact follow (z:=z) c t p q₀ (s.rule n) (by simpa only [SigmaPipe.tail,zero_add] using r)
    v₀ p₀ s₀ t₀

theorem obstruct (c : Chain v N τ a q d) (p : Candidates (coeff v ∘ U) (coeff v ∘ T) A Q S)
    (w : S.Finite) (x : ∀ m,m< h m)
    (g : Echo h (coeff v ∘ U ∘ z) (coeff v ∘ T ∘ z) A Q) : False := by
  let u := hyperfilter ℕ
  have m : Tendsto (fun n : ℕ => n) u atTop := tendsto_id.mono_left Nat.hyperfilter_le_atTop
  have l : Tendsto h u atTop := tendsto_atTop.2 fun j =>
    (m.eventually (eventually_ge_atTop j)).mono fun n e => le_trans e (x n).le
  obtain ⟨k,D,t⟩ := tests c w
  obtain ⟨V,f,r,v',s⟩ := slice g m
  have e := realize (z:=z) s c t p
  have : FiniteDimensional (R v) (hull A) :=
    sampled V _ h l (fun i => (s.span i).1) (e.mono fun _ y i => (y i).1)
  have : FiniteDimensional (R v) (hull Q) :=
    sampled V _ h l (fun i => (s.span i).2) (e.mono fun _ y i => (y i).2)
  exact SigmaTone.impossible c.tend c.left c.right c.step

end
end SigmaHelm

/-! A finite projected menu gives exact instructions on arbitrary long repeated prefixes. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R Price place)
open SigmaTone (ht inflate ht_add ht_mul ht_inv ht_neg seq)
open SigmaChord (Chain Returns Slot view)
variable {v : Ultrafilter ℕ} {a q h τ N P : ℕ → ℕ} {i j k m r d L : ℕ}
variable {F G : ℕ → ℚ} {x y : R v}
open SigmaTone (ofNat)
open SigmaCanto (Free Spot)
variable {w : Tendsto N v atTop}
open SigmaCanto (Flow frame frame_le form Split Row)
local notation "A" => seq v (view τ a)
local notation "Q" => seq v (view τ q)
open SigmaPipe (row coeff Hit)
variable {B : Subfield (R v)} {Z Y : Fin j → Slot 1 → R v}
open SigmaReed (gauge)
open SigmaPipe (Below Tested)
open SigmaMast (Near Light)
variable {S : Set (R v)} {D : Fin k → ℕ → ℕ}
open SigmaPipe (Slice Follows Cubic Echo)
variable {z : ℕ → Fin j}
open SigmaMast (light ready whole)
open SigmaTone (hull)
open SigmaPipe (cubic slice sampled)
variable {U T : Fin j → ℕ → Slot 1 → ℚ} {u : Ultrafilter ℕ}
open SigmaChord (source)

def Covers (v : Ultrafilter ℕ) (τ a q : ℕ → ℕ) (U T : Fin j → ℕ → Slot 1 → ℚ) :=
  ∀ i,∀ᶠ n in v,∃ t,Hit (view τ a n) (view τ q n) (U t n) (T t n) i

theorem no_projection (c : Chain v N τ a q d) (g : ∀ n,N (τ n)=N n) (r : Returns v τ)
    (l : ∀ i n,U i (τ n)=U i n ∧ T i (τ n)=T i n)
    (s : ∀ i j,coeff v (U i) j∈ground c.tend τ)
    (w : ∀ i j,coeff v (T i) j∈ground c.tend τ) (p : Covers v τ a q U T) : False := by
  have t (i : ℕ) : ∃ z : Fin j,∀ᶠ n in v,
      Hit (view τ a n) (view τ q n) (U z n) (T z n) i := by
    obtain ⟨z,_,h⟩ := SigmaChord.select (s:=univ)
      (P:=fun n z => Hit (view τ a n) (view τ q n) (U z n) (T z n) i)
      (by simpa only [mem_univ,true_and] using p i)
    exact ⟨z,h⟩
  choose z h using t
  have a' : Rules (coeff v ∘ U) (coeff v ∘ T) A Q := by
    intro i
    refine ⟨z i,?_⟩
    rw [Function.comp_apply,Function.comp_apply,SigmaPipe.row_read,SigmaPipe.row_read]
    exact ⟨Germ.coe_eq.mpr ((h i).mono fun _ h => h.1),Germ.coe_eq.mpr ((h i).mono fun _ h => h.2)⟩
  obtain ⟨S,y,u⟩ := candidates c g r (Z:=coeff v ∘ U) (Y:=coeff v ∘ T) s w a'
  obtain ⟨f,b,e⟩ := SigmaPipe.repeats (c:=U ∘ z) (b:=T ∘ z) r (fun i => l (z i)) h
  exact obstruct (z:=z) c u y b e

end
end SigmaHelm

/-! No rational coefficient bounds are needed on the original finite menu. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R Price place)
open SigmaTone (ht inflate ht_add ht_mul ht_inv ht_neg seq)
open SigmaChord (Chain Returns Slot view)
variable {v : Ultrafilter ℕ} {a q h τ N P : ℕ → ℕ} {i j k m r d L : ℕ}
variable {F G : ℕ → ℚ} {x y : R v}
open SigmaTone (ofNat)
open SigmaCanto (Free Spot)
variable {w : Tendsto N v atTop}
open SigmaCanto (Flow frame frame_le form Split Row)
local notation "A" => seq v (view τ a)
local notation "Q" => seq v (view τ q)
open SigmaPipe (row coeff Hit)
variable {B : Subfield (R v)} {Z Y : Fin j → Slot 1 → R v}
open SigmaReed (gauge)
open SigmaPipe (Below Tested)
open SigmaMast (Near Light)
variable {S : Set (R v)} {D : Fin k → ℕ → ℕ}
open SigmaPipe (Slice Follows Cubic Echo)
variable {z : ℕ → Fin j}
open SigmaMast (light ready whole)
open SigmaTone (hull)
open SigmaPipe (cubic slice sampled)
variable {U T : Fin j → ℕ → Slot 1 → ℚ} {u : Ultrafilter ℕ}
open SigmaChord (source)

theorem impossible (c : Chain v N τ a q d) (g : ∀ n,N (τ n)=N n) (r : Returns v τ)
    (l : ∀ i n,U i (τ n)=U i n ∧ T i (τ n)=T i n)
    (p : Covers v τ a q U T) : False := by
  choose U' u z e using fun i => project (c:=U i) c.tend g (fun n => (l i n).1) d
  choose T' t b f using fun i => project (c:=T i) c.tend g (fun n => (l i n).2) d
  refine no_projection (U:=U') (T:=T') c g r (fun i n => ⟨u i n,t i n⟩) z b ?_
  intro i
  filter_upwards [p i,eventually_all.mpr e,eventually_all.mpr f,c.left i,c.right i,
    c.left (i+1),c.right (i+1),c.tend.eventually (eventually_ge_atTop 1)]
    with n p₀ h₀ h₁ a₀ q₀ a₁ q₁ h
  obtain ⟨k,w₀,w₁⟩ := p₀
  let v := (source (view τ a n) (view τ q n) i : Slot 1 → ℕ)
  have l₀ : ∀ j,v j≤ N n^d := by
    rintro (_|⟨j,_|_⟩)
    · exact one_le_pow₀ h
    · rw [Subsingleton.elim j (0:Fin 1)]
      exact q₀.2.2
    rw [Subsingleton.elim j (0:Fin 1)]
    exact a₀.2.2
  exact ⟨k,(h₀ k v l₀ _ a₁.2.2 w₀.symm).symm,(h₁ k v l₀ _ q₁.2.2 w₁.symm).symm⟩

end
end SigmaHelm

/-! Finite chains with one affine prediction from the last pair at every step. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaChord (Chain Slot source shift sample advance level read_sample)
open SigmaPipe (Hit)
variable {M L d m i j : ℕ} {a q : ℕ → ℕ} {Z Y : Fin j → Slot 1 → ℚ}

structure Fits (d M L : ℕ) (a q : ℕ → ℕ) (Z Y : Fin j → Slot 1 → ℚ) : Prop where
  left : SigmaTone.PrimeBox d M L a
  right : SigmaTone.PrimeBox d M L q
  step : ∀ i< L,SigmaTone.Pair a q i
  rem : ∀ i≤ L,q i%3=2
  apply : ∀ i,i+1≤ L → ∃ z,Hit a q (Z z) (Y z) i

lemma Fits.cut (w : Fits d M L a q Z Y) (e : m≤ L) : Fits d M m a q Z Y :=
  ⟨fun _ t => w.left _ (t.trans e),fun _ t => w.right _ (t.trans e),
   fun _ t => w.step _ (t.trans_le e),fun _ t => w.rem _ (t.trans e),
   fun _ t => w.apply _ (t.trans e)⟩

lemma Fits.shifted (w : Fits d M L a q Z Y) (e : m+i+1≤ L) :
    ∃ z,Hit (shift a m) (shift q m) (Z z) (Y z) i := by
  obtain ⟨z,h⟩ := w.apply _ e
  have s : (source (shift a m) (shift q m) i : Slot 1 → ℕ)=source a q (m+i) := by
    funext x
    rcases x with _|⟨t,_|_⟩ <;> simp only [source,shift,add_assoc]
  refine ⟨z,?_⟩
  rw [Hit,s]
  simpa only [Hit,shift,add_assoc] using h

end
end SigmaHelm

/-! A uniform bound independent of all numerators, denominators, and their prime factors. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaChord (Chain Slot source shift sample advance level read_sample)
open SigmaPipe (Hit)
variable {M L d m i j : ℕ} {a q : ℕ → ℕ} {Z Y : Fin j → Slot 1 → ℚ}

def Cover (d j M L : ℕ) :=
  ∃ (a q : ℕ → ℕ) (Z Y : Fin j → Slot 1 → ℚ),Fits d M L a q Z Y

lemma threshold (d j : ℕ) : ∃ L,∀ M≥ L,¬ Cover d j M L := by
  by_contra! h
  unfold Cover at h
  choose M z x y Z Y w using h
  obtain ⟨u,s,e⟩ := SigmaChord.positions
  have t : Tendsto (M ∘ level) u atTop :=
    tendsto_atTop.2 fun l => (e l).mono fun n v =>
      (le_trans (Nat.le_add_left l (SigmaChord.pos n)) v.le).trans (z _)
  have c : Chain u (M ∘ level) advance (sample x) (sample y) d := by
    refine ⟨t,fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
    · filter_upwards [e i] with n l
      rw [read_sample]
      exact (w (level n)).left _ l.le
    · filter_upwards [e i] with n l
      rw [read_sample]
      exact (w (level n)).right _ l.le
    · filter_upwards [e i] with n l
      rw [read_sample,read_sample]
      exact (w (level n)).step _ l
    · filter_upwards [e i] with n l
      rw [read_sample]
      exact (w (level n)).rem _ l.le
  refine impossible (U:=fun i n => Z (level n) i) (T:=fun i n => Y (level n) i)
    c (fun n => ?_) s (fun i n => ?_) (fun i => ?_)
  · simp only [Function.comp_apply,advance,level,Nat.unpair_pair]
  · simp only [advance,level,Nat.unpair_pair,and_self]
  filter_upwards [e (i+1)] with n l
  rw [read_sample,read_sample]
  exact (w (level n)).shifted (by omega)

theorem switching (d j : ℕ) :
    ∃ B,∀ M L,Cover d j M L → L ≤ B := by
  obtain ⟨t,s⟩ := SigmaHelm.threshold d j
  refine ⟨max t (t^d*(t^d)^2),fun M L h => ?_⟩
  obtain ⟨a,q,Z,Y,w⟩ := h
  rcases le_total M t with y|y
  · have m := Nat.pow_le_pow_left y d
    exact (SigmaTone.short_box w.left w.right w.step).trans
      ((Nat.mul_le_mul m (Nat.pow_le_pow_left m 2)).trans (le_max_right _ _))
  rcases le_total L t with z|z
  · exact z.trans (le_max_left _ _)
  exact (s M y ⟨a,q,Z,Y,w.cut z⟩).elim

end
end SigmaHelm

/-! The length bound also applies to affine forms over any characteristic zero field. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaChord (Chain Slot source shift sample advance level read_sample)
open SigmaPipe (Hit)
variable {M L d m i j : ℕ} {a q : ℕ → ℕ} {Z Y : Fin j → Slot 1 → ℚ}
open SigmaPipe (value)
open SigmaTone (PrimeBox Pair)
variable {K : Type} [Field K] [CharZero K]

lemma descend (K : Type) [Field K] [CharZero K] :
    ∃ p : K →ₗ[ℚ] ℚ,∀ n : ℕ,p (n:K)=n := by
  obtain ⟨p,t⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective ℚ K))
  refine ⟨p,fun n => ?_⟩
  have u : p (algebraMap ℚ K (n:ℚ))=n := LinearMap.congr_fun t n
  rwa [map_natCast] at u

def slots (p : K →ₗ[ℚ] ℚ) (c s t : K) : Slot 1 → ℚ
  | none => p t
  | some (_,true) => p c
  | some (_,false) => p s

lemma evaluate (p : K →ₗ[ℚ] ℚ) (c s t : K) (i : ℕ) :
    value (slots p c s t) (source a q i)=p (c*a i+s*q i+t) := by
  rw [value,SigmaHarp.dot,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_unique,
    Fintype.sum_bool]
  have h (x : K) (n : ℕ) : p (x*n)=p x*n := by
    rw [mul_comm,←nsmul_eq_mul,map_nsmul,nsmul_eq_mul,mul_comm]
  simp [slots,source,h]
  ring

end
end SigmaHelm

/-! A uniform obstruction to any fixed finite number of one-step affine rules. -/

namespace SigmaHelm
noncomputable section
open Filter Finset
open scoped Classical
open SigmaChord (Chain Slot source shift sample advance level read_sample)
open SigmaPipe (Hit)
variable {M L d m i j : ℕ} {a q : ℕ → ℕ} {Z Y : Fin j → Slot 1 → ℚ}
open SigmaPipe (value)
open SigmaTone (PrimeBox Pair)
variable {K : Type} [Field K] [CharZero K]

theorem affine (d j : ℕ) :
    ∃ B : ℕ,∀ M L : ℕ,∀ a q : ℕ → ℕ,PrimeBox d M L a → PrimeBox d M L q →
      (∀ i< L,Pair a q i) → (∀ i≤ L,q i%3=2) →
      ∀ (F : Type) [Field F] [CharZero F] (u v w x y z : Fin j → F),
        (∀ i< L,∃ t : Fin j,(a (i+1):F)=u t*a i+v t*q i+w t ∧
          (q (i+1):F)=x t*a i+y t*q i+z t) → L≤ B := by
  obtain ⟨B,h⟩ := switching d j
  refine ⟨B,?_⟩
  intro M L a q p g r s F _ _ u v w x y z e
  obtain ⟨f,t⟩ := descend F
  refine h M L ⟨a,q,fun i => slots f (u i) (v i) (w i),fun i => slots f (x i) (y i) (z i),
    p,g,r,s,fun i l => ?_⟩
  obtain ⟨k,a₀,q₀⟩ := e i l
  exact ⟨k,by rw [evaluate,←a₀,t],by rw [evaluate,←q₀,t]⟩

end
end SigmaHelm

#print axioms SigmaHelm.project
#print axioms SigmaHelm.observed
#print axioms SigmaHelm.candidates
#print axioms SigmaHelm.impossible
#print axioms SigmaHelm.switching
#print axioms SigmaHelm.affine
