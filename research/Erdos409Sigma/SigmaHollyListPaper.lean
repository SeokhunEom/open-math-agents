import SigmaHollyPaper
import SigmaShapeBoundsAll

/-! Short lists after three marks for the ninth-power cofactor test. -/

/-! The ninth-power test also saves on the cubic cofactor in a degree-five path. -/

namespace SigmaHolly
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L c d s h x y a b z u v : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}
open SigmaRigidPaths (Matches Seen charts Nonlinear OnAny)
open SigmaShapeBounds (Short Big)
variable {α β : ℕ} {Q₀ A₀ : ℕ → ℕ} {W : Finset (ℕ → Frame)}

lemma cofactor (n : 0< N) (p : Row N q A) (l : A^9≤ N^8*q^10)
    (e : 7≤ k) : ¬Big N k 3 A := by
  have a : A^14≤ N^33 := by
    calc
      _ = A^9*A^5 := by ring
      _ ≤ (N^8*q^10)*A^5 := Nat.mul_le_mul_right _ l
      _ = N^8*(A*q^2)^5 := by ring
      _ ≤ N^8*(N^5)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p.size _)
      _ = _ := by ring
  intro h
  have w := Nat.pow_lt_pow_left h (by decide : (14:ℕ)≠0)
  have g := Nat.pow_le_pow_left a k
  rw [←pow_mul,←pow_mul] at w g
  rw [mul_comm 14 k] at g
  exact w.not_ge (g.trans (Nat.pow_le_pow_right n (by omega)))

lemma fifth (w : Matches N 4 Z Q₀ A₀) (d : total (Z 0)=5) :
    ∃ i≤1,(Z i).2.natDegree=3 := by
  rcases w.2.1.types with ⟨m,_⟩|⟨_,f⟩
  · omega
  obtain ⟨i,l,m⟩ : ∃ i≤1,SigmaTurning.Cubic (charts Z i) := by
    rcases f 0 (by decide) with u|u
    · exact ⟨0,by decide,u⟩
    exact ⟨1,by decide,u⟩
  have g := m.2
  have e := (w.2.1.nonlinear i (by omega)).axis_degree
  simp only [charts,SigmaRigidPaths.chart,natDegree_comp,(SigmaRigidPaths.inverse e).2.2,
    mul_one] at g
  exact ⟨_,l,g⟩

lemma family_four (w : Matches N 4 Z Q₀ A₀) (d : total (Z 0)=4) :
    Family 4 4 Z := by
  refine ⟨⟨w.1.path.step,?_⟩,fun i h => (w.1.degrees i h).trans d⟩
  intro i h
  have a := w.2.1.nonlinear i h
  unfold Nonlinear at a
  omega

#print axioms cofactor
#print axioms fifth
#print axioms family_four
end
end SigmaHolly

/-! The ninth-power estimate on one rational chart family covers both possible state degrees. -/

namespace SigmaHolly
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L c d s h x y a b z u v : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}
open SigmaRigidPaths (Matches Seen charts Nonlinear OnAny)
open SigmaShapeBounds (Short Big)
variable {α β : ℕ} {Q₀ A₀ : ℕ → ℕ} {W : Finset (ℕ → Frame)}

def From (N B : ℕ) (Z : ℕ → Frame) (t : ℕ) :=
  ∃ Q A,Matches N 4 Z Q A ∧ t=min (Q 0) (A 0) ∧ ∀ i≤4,(A i)^9≤ B^8*(Q i)^10

lemma From.small (x : From N B Z t) : t≤ N^2 := by
  obtain ⟨_,_,w,rfl,_⟩ := x
  exact SigmaContinuation.min_upper (w.1.run.row 0 (by decide))

lemma From.fits (x : From N B Z t) {i : ℕ} (j : i≤4) :
    ∃ q a : ℕ,Row N q a ∧ Record (Z i) t q a ∧ a^9≤ B^8*q^10 := by
  obtain ⟨_,_,w,rfl,k⟩ := x
  exact ⟨_,_,w.1.run.row i (by omega),w.1.fits i (by omega),k i j⟩

theorem single (k : ℕ) (p : 6≤ k) :
    ∀ᶠ N : ℕ in atTop,∀ B : ℕ,0< B → B^k≤ N^(k-1) →
    ∀ Z S,(∀ t∈ (S : Finset ℕ),From N B Z t) → S.card^(2*k)≤ N^(2*k-1) := by
  filter_upwards [sparse k p,SigmaShapeBounds.short (2*k) (by omega),eventually_gt_atTop 0]
    with N w g n
  intro B b e Z S f
  rcases S.eq_empty_or_nonempty with u|⟨t,u⟩
  · rw [u,card_empty,Nat.zero_pow (by omega)];omega
  obtain ⟨Q,A,m,_,_⟩ := f _ u
  rcases m.2.1.types with ⟨y,_⟩|⟨y,_⟩
  · refine w B b e 4 (by decide) Z (family_four m y) S ?_
      (fun _ r _ j => (f _ j).fits r)
    intro i l
    refine ⟨(f _ l).small,?_⟩
    obtain ⟨_,_,a,rfl,_⟩ := f _ l
    exact fun j h => ⟨_,_,a.1.run.row j h,a.1.fits j h⟩
  obtain ⟨i,v,d⟩ := fifth m y
  obtain ⟨V,o,h⟩ := g (Z i).2 (by omega) (by omega)
  suffices r : S⊆V from (Nat.pow_le_pow_left (card_le_card r) _).trans o
  have l : B≤ N := (Nat.pow_le_pow_iff_left (show k≠0 by omega)).mp
    (e.trans (Nat.pow_le_pow_right n (by omega)))
  intro a j
  obtain ⟨q,c,t₀,p₀,r⟩ := (f _ j).fits (v.trans (by decide))
  by_contra z
  have x := h _ _ (f _ j).small p₀.2 z
  rw [d] at x
  exact cofactor n t₀ (r.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left l 8))) (by omega) x

#print axioms From
#print axioms From.small
#print axioms From.fits
#print axioms single
end
end SigmaHolly

/-! Three initial marks give a power-saving list of actual prime pairs under a common ninth-power test. -/

namespace SigmaHolly
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L c d s h x y a b z u v : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}
open SigmaRigidPaths (Matches Seen charts Nonlinear OnAny)
open SigmaShapeBounds (Short Big)
variable {α β : ℕ} {Q₀ A₀ : ℕ → ℕ} {W : Finset (ℕ → Frame)}

def pairs (N B : ℕ) (Z : ℕ → Frame) :=
  ((range (N^2+1)).filter (From N B Z)).image (SigmaTurning.pick (Z 0))

theorem union_bound (k : ℕ) (p : 6≤ k) :
    ∀ᶠ N : ℕ in atTop,∀ B : ℕ,0< B → B^k≤ N^(k-1) →
    ∀ W : Finset (ℕ → Frame),W.card^(3*(4*k))≤ N →
      (W.biUnion (pairs N B)).card^(4*k)≤ N^(4*k-1) := by
  filter_upwards [single k p] with N h
  intro B b o W v
  rcases W.eq_empty_or_nonempty with u|u
  · simp [u,show k≠0 by omega]
  obtain ⟨Z,_,m⟩ := W.exists_max_image (fun z => (pairs N B z).card) u
  have y := card_biUnion_le_card_mul W (pairs N B) (pairs N B Z).card m
  have r : (pairs N B Z).card^(2*k)≤ N^(2*k-1) :=
    (Nat.pow_le_pow_left card_image_le _).trans
      (h _ b o Z _ fun _ g => (mem_filter.mp g).2)
  have t : W.card^(4*k)≤ N := (Nat.pow_le_pow_right (card_pos.mpr u)
    (by omega : 4*k≤3*(4*k))).trans v
  apply (Nat.pow_le_pow_left y _).trans
  rw [show 4*k=(2*k)*2 by omega] at t
  rw [mul_pow,show 4*k=(2*k)*2 by omega,pow_mul (pairs N B Z).card]
  apply (Nat.mul_le_mul t (Nat.pow_le_pow_left r 2)).trans
  rw [←pow_mul,←pow_succ',show (2*k-1)*2+1=2*k*2-1 by omega]

lemma included (w : Seen N 4 W Q₀ A₀) (g : ∀ i≤4,(A₀ i)^9≤ B^8*(Q₀ i)^10) :
    (Q₀ 0,A₀ 0)∈ W.biUnion (pairs N B) := by
  obtain ⟨Z,l,t⟩ := w
  have v : From N B Z (min (Q₀ 0) (A₀ 0)) := ⟨_,_,t,rfl,g⟩
  exact mem_biUnion.mpr ⟨_,l,mem_image.mpr ⟨_,mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le v.small),v⟩,(t.1.fits 0 (by decide)).pick_eq⟩⟩

theorem marked (k n : ℕ) (p : 6≤ k) :
    ∀ᶠ N : ℕ in atTop,∀ B : ℕ,0< B → B^k≤ N^(k-1) →
    ∀ D : Finset (Polynomial (ℤ[X])),D.card^(12*(4*k))≤ N →
    (∀ P∈D,SigmaAtlas.Bidegree n P) →
    ∃ J E : Finset (ℕ × ℕ),J.card^48≤ N^47 ∧ E.card^(4*k)≤ N^(4*k-1) ∧
    ∀ Q A,SigmaTurning.Run N 6 Q A → SigmaAtlas.Residues Q →
      (∀ i≤2,OnAny D (Q i) (A i)) → (∀ i≤6,(A i)^9≤ B^8*(Q i)^10) →
      ∃ i≤2,(Q i,A i)∈J ∨ (Q i,A i)∈E := by
  filter_upwards [SigmaRigidPaths.family 4 (4*k) n (by decide) (by omega),
    union_bound k p] with N l w
  intro B j g D t z
  obtain ⟨_,J,W,_,b,c,_,u⟩ := l D t z
  refine ⟨J,_,b,w _ j g _ c,?_⟩
  intro Q A v r o h
  obtain ⟨i,y,s⟩ := u Q A v r o
  exact ⟨i,y,s.imp_right fun f => included (Q₀:=fun m => Q (i+m)) (A₀:=fun m => A (i+m)) f
    (fun m k => h (i+m) (by omega))⟩

#print axioms pairs
#print axioms union_bound
#print axioms included
#print axioms marked
end
end SigmaHolly

/-! Allow ratios up to a power saving below the weighted mean of eight copies of the level and one of the base. -/

namespace SigmaHolly
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L c d s h x y a b z u v : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}
open SigmaRigidPaths (Matches Seen charts Nonlinear OnAny)
open SigmaShapeBounds (Short Big)
variable {α β : ℕ} {Q₀ A₀ : ℕ → ℕ} {W : Finset (ℕ → Frame)}

def Ratio (k N a q : ℕ) : Prop := (a^9)^k≤ N^(8*k-1)*(q^10)^k

lemma ratio_bound (p : 0< k) (m : 0< N) (s : 2^(2*(8*k))≤ N) :
    ∃ B : ℕ,0< B ∧ B^(2*(8*k))≤ N^(2*(8*k)-1) ∧ ∀ a q,Ratio k N a q → a^9≤ B^8*q^10 := by
  let x := Nat.nthRoot (8*k) (N^(8*k-1))
  have r : 0<8*k := by omega
  have a : 1≤ x := (Nat.le_nthRoot_iff r.ne').mpr (by rw [one_pow];exact Nat.one_le_pow _ _ m)
  have b : x^(8*k)≤ N^(8*k-1) := (Nat.le_nthRoot_iff r.ne').mp le_rfl
  have c : N^(8*k-1)≤(2*x)^(8*k) := by
    by_contra! t
    have u : 2*x≤ x := (Nat.le_nthRoot_iff r.ne').mpr t.le
    omega
  refine ⟨2*x,by omega,?_,?_⟩
  · rw [mul_comm 2 (8*k)] at s
    rw [mul_pow,mul_comm 2 (8*k),pow_mul x]
    apply (Nat.mul_le_mul s (Nat.pow_le_pow_left b 2)).trans
    rw [←pow_mul,←pow_succ',show (8*k-1)*2+1=8*k*2-1 by omega]
  intro y q g
  apply (Nat.pow_le_pow_iff_left p.ne').mp
  rw [mul_pow]
  rw [pow_mul] at c
  exact le_trans g (Nat.mul_le_mul_right _ c)

theorem ratio_lists (k n : ℕ) (p : 0< k) :
    ∀ᶠ N : ℕ in atTop,∀ D : Finset (Polynomial (ℤ[X])),D.card^(768*k)≤ N →
    (∀ P∈D,SigmaAtlas.Bidegree n P) →
    ∃ J E : Finset (ℕ × ℕ),J.card^48≤ N^47 ∧ E.card^(64*k)≤ N^(64*k-1) ∧
    ∀ Q A,SigmaTurning.Run N 6 Q A → SigmaAtlas.Residues Q →
      (∀ i≤2,OnAny D (Q i) (A i)) → (∀ i≤6,Ratio k N (A i) (Q i)) →
      ∃ i≤2,(Q i,A i)∈J ∨ (Q i,A i)∈E := by
  filter_upwards [marked (2*(8*k)) n (by omega),eventually_ge_atTop (2^(2*(8*k))),
    eventually_gt_atTop 0] with N w s t
  intro D g y
  obtain ⟨B,r,m,h⟩ := ratio_bound (by omega : 0< k) t s
  rw [show 768*k=12*(4*(2*(8*k))) by omega] at g
  obtain ⟨J,E,j,e,l⟩ := w B r m D g y
  rw [show 4*(2*(8*k))=64*k by omega] at e
  exact ⟨J,E,j,e,fun Q A b v f u => l _ _ b v f (fun i z => h _ _ (u i z))⟩

#print axioms Ratio
#print axioms ratio_bound
#print axioms ratio_lists
end
end SigmaHolly
