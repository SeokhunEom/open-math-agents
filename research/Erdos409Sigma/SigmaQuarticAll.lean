import SigmaShortStartAll

/-! Use the linear prime as coordinate. Each cofactor becomes a quadratic in that coordinate. -/

namespace SigmaQuartic
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)
open SigmaLocalLift (EntryBound Uniform Free Clear)
open SigmaTurning (Run)
open SigmaLongPaths (invLine inverse)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}

structure Quartic (f : Frame) : Prop where
  linear : f.1.natDegree=1
  two : f.2.natDegree=2

def chart (f : Frame) := f.2.comp (invLine f.1)

def plain (P : ℚ[X]) : Frame := (X,P)

lemma Quartic.four (h : Quartic f) : total f=4 := by rw [total,h.linear,h.two]

lemma Quartic.degree (h : Quartic f) : (chart f).natDegree=2 := by
  rw [chart,natDegree_comp,h.two,(inverse h.linear).2.2]

lemma Quartic.recover (h : Quartic f) : (chart f).comp f.1=f.2 := by
  rw [chart,comp_assoc,(inverse h.linear).2.1,comp_X]

lemma Quartic.value (h : Quartic f) (j : Record f t q a) : (chart f).eval (q:ℚ)=a := by
  rw [←j.1,←eval_comp,h.recover,j.2]

lemma Quartic.model (h : Quartic f) : SigmaTurning.Model (plain (chart f)) :=
  .inl ⟨rfl,.inl h.degree⟩

lemma Quartic.lc (h : Quartic f) (e : IntegralRow f L F G) :
    (chart f).leadingCoeff*(F.leadingCoeff:ℚ)^4=L := by
  have m := congrArg Polynomial.leadingCoeff h.recover
  rw [leadingCoeff_comp (by rw [h.linear];decide),h.degree,e.base.lc,e.cofactor.lc] at m
  rw [show 4=2+2 from rfl,pow_add,←mul_assoc,m,←e.product]
  push_cast
  rfl

def change (f g : Frame) : Frame :=
  (g.1.comp (invLine f.1),g.2.comp (invLine f.1))

lemma Quartic.step (h : Quartic f) (e : start g=finish f) :
    start (change f g)=finish (plain (chart f)) := by
  have j := congrArg (fun P : ℚ[X] => P.comp (invLine f.1)) e
  simp only [start,finish,mul_comp,pow_comp,sub_comp,add_comp,one_comp,(inverse h.linear).1] at j
  exact j

lemma Quartic.root (h : Quartic f) (e : g.1.eval w₀=0) :
    (change f g).1.eval (f.1.eval w₀)=0 := by
  change (g.1.comp (invLine f.1)).eval (f.1.eval w₀)=0
  have j := congrArg (Polynomial.eval w₀) (inverse h.linear).2.1
  rw [eval_comp,eval_X] at j
  rw [eval_comp,j,e]

#print axioms Quartic.lc
#print axioms Quartic.step
#print axioms Quartic.root
end
end SigmaQuartic

/-! The slope of each base, one norm divisor and one bit suffice to recover the entire quadratic. -/

namespace SigmaQuartic
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)
open SigmaLocalLift (EntryBound Uniform Free Clear)
open SigmaTurning (Run)
open SigmaLongPaths (invLine inverse)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}

abbrev Label := ℤ × ℤ × ℤ × Bool

def Contact (P : ℚ[X]) (w : ℚ) : Prop :=
  ∃ f : Frame,start f=finish (plain P) ∧ f.1.eval w=0

def Encodes (L : ℤ) (d : Label) (P : ℚ[X]) : Prop :=
  P.natDegree=2 ∧ d.1≠0 ∧ d.2.1≠0 ∧ P.leadingCoeff*(d.1:ℚ)^4=L ∧
    ∃ w : ℚ,Contact P w ∧ (d.2.1:ℚ)^2*(w^2+w+1)=(d.2.2.1:ℚ) ∧
      decide (0≤2*w+1)=d.2.2.2

theorem unique {d : Label} (h : Encodes L d P) (j : Encodes L d Q) : P=Q := by
  obtain ⟨m,c,s,u,w,⟨g,e,k⟩,y,b⟩ := h
  obtain ⟨n,_,_,v,t,⟨g',e',k'⟩,a,b'⟩ := j
  have l := mul_right_cancel₀ (pow_ne_zero 4 (by exact_mod_cast c : (d.1:ℚ)≠0)) (u.trans v.symm)
  have z := mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast s : (d.2.1:ℚ)≠0)) (y.trans a.symm)
  have r := SigmaLocalShape.side_eq z (b.trans b'.symm)
  subst t
  have x := SigmaLocalShape.cofactor e e' rfl k k'
  exact SigmaLocalShape.same m n l x.1 x.2

lemma norm (h : Quartic f) (e : start g=finish f)
    (m : IntegralRow f L F G) (n : IntegralRow g L H₀ I₀)
    (k : g.1.natDegree=1) :
    ∃ z : ℤ,z∣L^2 ∧ ∃ w : ℚ,Contact (chart f) w ∧
      (H₀.leadingCoeff:ℚ)^2*(w^2+w+1)=(z:ℚ) := by
  obtain ⟨w,j,a⟩ := SigmaSmallSteps.affine_zero n.base k
  have r : (finish f).eval w=0 := by rw [←e,start,eval_mul,eval_pow,a];ring
  obtain ⟨x,b⟩ := SigmaSmallSteps.scaled m.base j
  have d := SigmaSmallSteps.norm_dvd m.cofactor j r b
  rw [h.linear,pow_one,h.four] at d
  refine ⟨_,dvd_trans d ?_,f.1.eval w,⟨change f g,h.step e,h.root a⟩,?_⟩
  · rw [show 4=2*2 from rfl,pow_mul]
    exact pow_dvd_pow_of_dvd (n.product ▸ dvd_mul_left _ _) _
  rw [h.linear,pow_one] at b
  push_cast
  rw [←b]
  ring

#print axioms unique
#print axioms norm
end
end SigmaQuartic

/-! Signed divisors of the square of the leading coefficient suffice for all three integer entries. -/

namespace SigmaQuartic
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)
open SigmaLocalLift (EntryBound Uniform Free Clear)
open SigmaTurning (Run)
open SigmaLongPaths (invLine inverse)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}

def choices (L : ℤ) : Finset ℤ :=
  (L.natAbs^2).divisors.image Int.ofNat ∪ (L.natAbs^2).divisors.image (fun i : ℕ => -(i:ℤ))

lemma mem_choices (h : L≠0) (a : x∣L^2) : x∈choices L := by
  have j := Int.natAbs_dvd_natAbs.mpr a
  rw [Int.natAbs_pow] at j
  have y := Nat.mem_divisors.mpr ⟨j,pow_ne_zero _ (Int.natAbs_ne_zero.mpr h)⟩
  by_cases b : 0≤ x
  · exact mem_union_left _ (mem_image.mpr ⟨_,y,by change (x.natAbs:ℤ)=x
                                                  rw [Int.natCast_natAbs,abs_of_nonneg b]⟩)
  exact mem_union_right _ (mem_image.mpr ⟨_,y,by
    rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge b),neg_neg]⟩)

lemma choices_card (L : ℤ) : (choices L).card≤2*(L.natAbs^2).divisors.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

def labels (L : ℤ) : Finset Label := choices L ×ˢ choices L ×ˢ choices L ×ˢ (univ : Finset Bool)

def read (L : ℤ) (d : Label) : ℚ[X] :=
  if h : ∃ P,Encodes L d P then h.choose else 0

def alphabet (L : ℤ) := (labels L).image (read L)

def count (L : ℤ) := 2*(2*(L.natAbs^2).divisors.card)^3

lemma alphabet_card (L : ℤ) : (alphabet L).card≤ count L := by
  apply card_image_le.trans
  simp only [labels,card_product,card_univ,Fintype.card_bool]
  have m := choices_card L
  apply (Nat.mul_le_mul m (Nat.mul_le_mul m (Nat.mul_le_mul_right 2 m))).trans
  exact le_of_eq (by unfold count;ring)

lemma encode {d : Label} (s : Encodes L d P) (u : d∈labels L) : P∈alphabet L := by
  apply mem_image.mpr
  refine ⟨_,u,?_⟩
  unfold read
  split
  · exact unique (Exists.choose_spec _) s
  · exact False.elim (by rename_i h;exact h ⟨_,s⟩)

#print axioms mem_choices
#print axioms alphabet_card
#print axioms encode
end
end SigmaQuartic

/-! Membership in the uniform alphabet and strict increase on any realized transition. -/

namespace SigmaQuartic
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)
open SigmaLocalLift (EntryBound Uniform Free Clear)
open SigmaTurning (Run)
open SigmaLongPaths (invLine inverse)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}

theorem member (l : L≠0) (h : Quartic f) (k : Quartic g) (e : start g=finish f)
    (p : Modelled f L) (r : Modelled g L) : chart f∈alphabet L := by
  obtain ⟨F,G,m⟩ := p
  obtain ⟨J,H₀,n⟩ := r
  obtain ⟨z,a,w,v,b⟩ := norm h e m n k.linear
  have c : F.leadingCoeff∣L :=
    m.product ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _
  have s : J.leadingCoeff∣L :=
    n.product ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _
  let d : Label := (F.leadingCoeff,J.leadingCoeff,z,decide (0≤2*w+1))
  have i : Encodes L d (chart f) := ⟨h.degree,ne_zero_of_dvd_ne_zero l c,
    ne_zero_of_dvd_ne_zero l s,h.lc m,w,v,b,rfl⟩
  apply encode i
  have u : L∣L^2 := dvd_pow_self _ (by decide)
  exact mem_product.mpr ⟨mem_choices l (dvd_trans c u),mem_product.mpr
    ⟨mem_choices l (dvd_trans s u),mem_product.mpr ⟨mem_choices l a,mem_univ _⟩⟩⟩

lemma Quartic.next (h : Quartic f) (k : Quartic g) (e : start g=finish f) :
    finish (plain (chart f))=(start (plain (chart g))).comp (change f g).1 := by
  rw [←h.step e]
  change g.2.comp (invLine f.1)*(g.1.comp (invLine f.1))^2=
    (chart g*X^2).comp (g.1.comp (invLine f.1))
  rw [mul_comp,pow_comp,X_comp,←comp_assoc,k.recover]

theorem before (h : Quartic f) (k : Quartic g) (e : start g=finish f)
    (p : Record f t q a) (r : Record g t u b) (s : 3≤ a) :
    SigmaTurning.Before (chart f) (chart g) := by
  have v : (change f g).1.eval (q:ℚ)=(u:ℚ) := by
    change (g.1.comp (invLine f.1)).eval (q:ℚ)=(u:ℚ)
    have j := congrArg (Polynomial.eval (t:ℚ)) (inverse h.linear).2.1
    rw [eval_comp,eval_X,p.1] at j
    rw [eval_comp,j,r.1]
  have m : SigmaTurning.Link (plain (chart f)) (plain (chart g)) q u :=
    ⟨_,h.next k e,v⟩
  have o : Quartic (plain (chart f)) := ⟨natDegree_X,h.degree⟩
  apply m.before h.model k.model o.four
  change 3≤ (chart f).eval (q:ℚ)
  rw [h.value p]
  exact_mod_cast s

#print axioms member
#print axioms Quartic.next
#print axioms before
end
end SigmaQuartic

/-! The number of preceding charts increases strictly at each step, with no bound on the sizes of the other coefficients. -/

namespace SigmaQuartic
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)
open SigmaLocalLift (EntryBound Uniform Free Clear)
open SigmaTurning (Run)
open SigmaLongPaths (invLine inverse)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}

def height (L : ℤ) (P : ℚ[X]) :=
  ((alphabet L).filter (fun Q => SigmaTurning.Before Q P)).card

lemma height_le (L : ℤ) (P : ℚ[X]) : height L P≤ count L :=
  (card_filter_le _ _).trans (alphabet_card L)

lemma increases (u : P∈alphabet L) (e : SigmaTurning.Before P Q) :
    height L P< height L Q := by
  apply card_lt_card
  constructor
  · intro A h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,((mem_filter.mp h).2).trans e⟩
  intro h
  exact (mem_filter.mp (h (mem_filter.mpr ⟨u,e⟩))).2.irrefl

theorem rises (l : L≠0) (h : Quartic f) (k : Quartic g) (e : start g=finish f)
    (w : Modelled f L) (y : Modelled g L)
    (p : Record f t q a) (r : Record g t u b) (s : 3≤ a) :
    height L (chart f)< height L (chart g) :=
  increases (member l h k e w y) (before h k e p r s)

theorem length (l : L≠0) (y : ∀ i≤ K,Quartic (Z i) ∧ Modelled (Z i) L)
    (v : ∀ i< K,start (Z (i+1))=finish (Z i))
    (u : ∀ i≤ K,Record (Z i) t (Q₀ i) (A₀ i)) (s : ∀ i< K,3≤ A₀ i) :
    K≤2*(2*(L.natAbs^2).divisors.card)^3 := by
  have a (i) (m : i≤ K) : i≤ height L (chart (Z i)) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      obtain ⟨h,p⟩ := y i (by omega)
      obtain ⟨k,r⟩ := y _ m
      have z := rises l h k (v i m) p r (u i (by omega)) (u _ m) (s i m)
      exact (Nat.succ_le_succ (ih (by omega))).trans z
  exact (a K le_rfl).trans (height_le L _)

#print axioms height_le
#print axioms increases
#print axioms rises
#print axioms length
end
end SigmaQuartic

/-! Polynomial growth of the common leading coefficient allows only subpower length. -/

namespace SigmaQuartic
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)
open SigmaLocalLift (EntryBound Uniform Free Clear)
open SigmaTurning (Run)
open SigmaLongPaths (invLine inverse)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}

theorem small (d k : ℕ) (p : 0< k) :
    ∀ᶠ N : ℕ in atTop,∀ L : ℤ,L.natAbs≤ N^d → (count L)^k≤ N := by
  filter_upwards [SigmaLattice.divisors (d*2) (3*(k*2)) (by omega),
    eventually_ge_atTop (16^(k*2))] with N h v
  intro L a
  have b : L.natAbs^2≤ N^(d*2) := by rw [pow_mul];exact Nat.pow_le_pow_left a 2
  have e : count L=16*((L.natAbs^2).divisors.card)^3 := by unfold count;ring
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  rw [e,←pow_mul,mul_pow,←pow_mul,sq N]
  exact Nat.mul_le_mul v (h _ b)

theorem subpower (d k : ℕ) (p : 0< k) :
    ∀ᶠ N : ℕ in atTop,∀ (K : ℕ) (Z : ℕ → Frame) (L : ℤ) (t : ℕ) (Q₀ A₀ : ℕ → ℕ),
      L≠0 → L.natAbs≤ N^d → (∀ i≤ K,Quartic (Z i) ∧ Modelled (Z i) L) →
      (∀ i< K,start (Z (i+1))=finish (Z i)) →
      (∀ i≤ K,Record (Z i) t (Q₀ i) (A₀ i)) → (∀ i< K,3≤ A₀ i) → K^k≤ N := by
  filter_upwards [small d k p] with N m
  intro K Z L t Q₀ A₀ l h j v u s
  exact (Nat.pow_le_pow_left (length l j v u s) k).trans (m L h)

#print axioms small
#print axioms subpower
end
end SigmaQuartic
