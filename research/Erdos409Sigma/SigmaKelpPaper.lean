import SigmaShearwaterPaper
import SigmaShapeBoundsAll

/-! A common exceptional list for rigid paths on small collections of curves under any fixed power saving. -/

/-! The cubic cofactor on a degree five family is too small to avoid the exceptional set. -/

namespace SigmaKelp
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family)
open SigmaRigidPaths (Matches Seen charts Nonlinear OnAny)
open SigmaShapeBounds (Short Big)
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}
variable {Q₀ A₀ : ℕ → ℕ} {W : Finset (ℕ → Frame)}

def Limit (k N a q : ℕ) : Prop := a^k*N ≤ (q^2)^k

lemma cofactor (p : 0 < k) (n : 0 < N) (r : Row N q A)
    (l : Limit k N A q) : ¬Big N 12 3 A := by
  have m : A ≤ q^2 := (Nat.pow_le_pow_iff_left p.ne').mp
    ((Nat.le_mul_of_pos_right _ n).trans l)
  have y : A^2 ≤ N^5 := by rw [sq];exact (Nat.mul_le_mul_left _ m).trans r.size
  have t := Nat.pow_le_pow_left y 6
  rw [←pow_mul,←pow_mul] at t
  exact fun v => v.not_ge (t.trans (Nat.pow_le_pow_right n (by decide)))

lemma fifth (k : 1 ≤ K) (w : Matches N K Z Q₀ A₀) (d : total (Z 0)=5) :
    ∃ i≤1,(Z i).2.natDegree=3 := by
  rcases w.2.1.types with ⟨m,_⟩|⟨_,f⟩
  · omega
  obtain ⟨i,l,m⟩ : ∃ i≤1,SigmaTurning.Cubic (charts Z i) := by
    rcases f 0 (by omega) with u|u
    · exact ⟨0,by decide,u⟩
    exact ⟨1,by decide,u⟩
  have g := m.2
  have e := (w.2.1.nonlinear i (by omega)).axis_degree
  simp only [charts,SigmaRigidPaths.chart,natDegree_comp,(SigmaRigidPaths.inverse e).2.2,
    mul_one] at g
  exact ⟨_,l,g⟩

lemma family_four (w : Matches N K Z Q₀ A₀) (d : total (Z 0)=4) :
    Family 4 K Z := by
  refine ⟨⟨w.1.path.step,?_⟩,fun i h => (w.1.degrees i h).trans d⟩
  intro i h
  have a := w.2.1.nonlinear i h
  unfold Nonlinear at a
  omega

#print axioms Limit
#print axioms cofactor
#print axioms fifth
#print axioms family_four
end
end SigmaKelp

/-! Count the possible values of the initial smaller prime represented by one rigid path. -/

namespace SigmaKelp
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family)
open SigmaRigidPaths (Matches Seen charts Nonlinear OnAny)
open SigmaShapeBounds (Short Big)
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}
variable {Q₀ A₀ : ℕ → ℕ} {W : Finset (ℕ → Frame)}

def width (k : ℕ) := 14400*k+1

lemma wide (p : 0 < k) : 3 ≤ width k := by unfold width;omega

def From (k N : ℕ) (Z : ℕ → Frame) (t : ℕ) :=
  ∃ Q A,Matches N (width k) Z Q A ∧ t=min (Q 0) (A 0) ∧
    ∀ i≤ width k,Limit k N (A i) (Q i) ∧ (Q i)%3=2 ∧ (A i)%3=1

lemma From.small (x : From k N Z t) : t≤ N^2 := by
  obtain ⟨_,_,w,rfl,_⟩ := x
  exact SigmaContinuation.min_upper (w.1.run.row 0 (Nat.zero_le _))

lemma From.fits (x : From k N Z t) {i : ℕ} (j : i≤ width k) :
    ∃ q a : ℕ,Row N q a ∧ Record (Z i) t q a ∧ Limit k N a q ∧ q%3=2 ∧ a%3=1 := by
  obtain ⟨_,_,w,rfl,z⟩ := x
  exact ⟨_,_,w.1.run.row i j,w.1.fits i j,z i j⟩

theorem single (k : ℕ) (p : 0 < k) :
    ∀ᶠ N : ℕ in atTop,∀ Z S,(∀ t∈(S : Finset ℕ),From k N Z t) → S.card^12 ≤ N^11 := by
  filter_upwards [SigmaShearwater.sparse k p,SigmaShapeBounds.short 12 (by decide),
    eventually_gt_atTop 0] with N w g n
  intro Z S f
  rcases S.eq_empty_or_nonempty with u|⟨t,u⟩
  · rw [u,card_empty,Nat.zero_pow (by decide)];omega
  obtain ⟨Q,A,m,_,_⟩ := f _ u
  rcases m.2.1.types with ⟨y,_⟩|⟨y,_⟩
  · refine w (width k) le_rfl Z (family_four m y) S ?_ (fun _ r _ j => (f _ j).fits r)
    intro i l
    refine ⟨(f _ l).small,?_⟩
    obtain ⟨_,_,a,rfl,_⟩ := f _ l
    exact fun j h => ⟨_,_,a.1.run.row j h,a.1.fits j h⟩
  have u₁ : 1 ≤ width k := le_trans (by decide) (wide p)
  obtain ⟨i,v,d⟩ := fifth u₁ m y
  obtain ⟨V,o,h⟩ := g (Z i).2 (by omega) (by omega)
  suffices r : S⊆V from (Nat.pow_le_pow_left (card_le_card r) _).trans o
  intro a j
  obtain ⟨q,c,t₀,p₀,r,_⟩ := (f _ j).fits (v.trans u₁)
  by_contra z
  have x := h _ _ (f _ j).small p₀.2 z
  rw [d] at x
  exact cofactor p n t₀ r x

#print axioms width
#print axioms wide
#print axioms From
#print axioms From.small
#print axioms From.fits
#print axioms single
end
end SigmaKelp

/-! A short list of pairs for a small collection of rigid paths. -/

namespace SigmaKelp
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family)
open SigmaRigidPaths (Matches Seen charts Nonlinear OnAny)
open SigmaShapeBounds (Short Big)
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}
variable {Q₀ A₀ : ℕ → ℕ} {W : Finset (ℕ → Frame)}

def pairs (k N : ℕ) (Z : ℕ → Frame) :=
  ((range (N^2+1)).filter (From k N Z)).image (SigmaTurning.pick (Z 0))

theorem union_bound (k : ℕ) (p : 0 < k) :
    ∀ᶠ N : ℕ in atTop,∀ W : Finset (ℕ → Frame),W.card^72 ≤ N →
      (W.biUnion (pairs k N)).card^24 ≤ N^23 := by
  filter_upwards [single k p] with N h
  intro W v
  rcases W.eq_empty_or_nonempty with u|u
  · simp [u]
  obtain ⟨Z,_,m⟩ := W.exists_max_image (fun z => (pairs k N z).card) u
  have y := card_biUnion_le_card_mul W (pairs k N) (pairs k N Z).card m
  have r : (pairs k N Z).card^12 ≤ N^11 :=
    (Nat.pow_le_pow_left card_image_le _).trans (h Z _ fun _ g => (mem_filter.mp g).2)
  have t : W.card^24 ≤ N := (Nat.pow_le_pow_right (card_pos.mpr u) (by decide : 24≤72)).trans v
  apply (Nat.pow_le_pow_left y _).trans
  rw [mul_pow,show 24=12*2 by decide,pow_mul (pairs k N Z).card]
  apply (Nat.mul_le_mul t (Nat.pow_le_pow_left r 2)).trans
  rw [←pow_mul,←pow_succ']

lemma included (w : Seen N (width k) W Q₀ A₀)
    (g : ∀ i≤ width k,Limit k N (A₀ i) (Q₀ i) ∧ (Q₀ i)%3=2 ∧ (A₀ i)%3=1) :
    (Q₀ 0,A₀ 0)∈ W.biUnion (pairs k N) := by
  obtain ⟨Z,l,t⟩ := w
  have v : From k N Z (min (Q₀ 0) (A₀ 0)) := ⟨_,_,t,rfl,g⟩
  exact mem_biUnion.mpr ⟨_,l,mem_image.mpr ⟨_,mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le v.small),v⟩,(t.1.fits 0 (Nat.zero_le _)).pick_eq⟩⟩

theorem marked (k n : ℕ) (p : 0 < k) :
    ∀ᶠ N : ℕ in atTop,∀ D : Finset (Polynomial (ℤ[X])),D.card^(12*24) ≤ N →
    (∀ P∈D,SigmaAtlas.Bidegree n P) →
    ∃ J E : Finset (ℕ × ℕ),J.card^48 ≤ N^47 ∧ E.card^24 ≤ N^23 ∧
    ∀ Q A,SigmaTurning.Run N (width k+2) Q A → SigmaAtlas.Residues Q →
      (∀ i≤2,OnAny D (Q i) (A i)) →
      (∀ i≤ width k+2,Limit k N (A i) (Q i) ∧ (Q i)%3=2 ∧ (A i)%3=1) →
      ∃ i≤2,(Q i,A i)∈J ∨ (Q i,A i)∈E := by
  filter_upwards [SigmaRigidPaths.family (width k) 24 n (wide p) (by decide),
    union_bound k p] with N l w
  intro D t z
  obtain ⟨_,J,W,_,b,c,_,u⟩ := l D t z
  refine ⟨J,_,b,w _ c,?_⟩
  intro Q A v r o h
  obtain ⟨i,y,s⟩ := u Q A v r o
  exact ⟨i,y,s.imp_right fun f => included (Q₀:=fun m => Q (i+m)) (A₀:=fun m => A (i+m)) f
    (fun m k => h (i+m) (by omega))⟩

#print axioms pairs
#print axioms union_bound
#print axioms included
#print axioms marked
end
end SigmaKelp
