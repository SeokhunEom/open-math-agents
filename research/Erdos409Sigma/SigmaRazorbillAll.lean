import SigmaLoftAll
import SigmaAffinePrime

/-! A double-logarithmic length bound for actual prime chains admitting bounded affine changes, away from the quintic boundary. -/

/- Content of an integral product with a prime times a square as its constant coefficient. -/

namespace SigmaRazorbill
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaIntegralPaths (Whole Models IntegralRow content_value)
open SigmaLattice (Represents)
open SigmaTurning (Frame start finish)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
variable {P Q : ℚ[X]} {F G : ℤ[X]}
variable {N K k n i j a q D E : ℕ} {Z : ℕ → Frame}
variable {R x y L : ℤ} {f : Fin 4 → ℤ}
local notation "ι" => Int.castRingHom ℚ

lemma separate (pa : a.Prime) (z : E^2∣a*D^2) : E∣D := by
  by_cases hd : D=0
  · rw [hd];exact dvd_zero _
  have t := mul_ne_zero pa.ne_zero (pow_ne_zero 2 hd)
  have he := ne_zero_of_dvd_ne_zero t z
  have g := Nat.factorization_le_iff_dvd he t |>.mpr z
  rw [Nat.factorization_pow,Nat.factorization_mul pa.ne_zero (pow_ne_zero 2 hd),
    Nat.factorization_pow,pa.factorization] at g
  apply (Nat.factorization_le_iff_dvd (by rintro rfl;simp at he) hd).mp
  intro p
  have l := g p
  by_cases u : a=p
  · subst p
    simp only [Finsupp.smul_apply,smul_eq_mul,Finsupp.add_apply,Finsupp.single_eq_same] at l
    omega
  simp only [Finsupp.smul_apply,smul_eq_mul,Finsupp.add_apply,Finsupp.single_eq_of_ne (Ne.symm u)] at l
  omega

lemma denominator (P : ℚ[X]) : ∃ d : ℕ,0< d ∧ ∃ G,Represents G d P := by
  let J := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
  obtain ⟨b,h,k⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  have w : b ≠ (0:ℤ) := nonZeroDivisors.ne_zero h
  have z : J.map ι = C (b:ℚ)*P := by
    change J.map (algebraMap ℤ ℚ)=_
    rw [k,Algebra.smul_def]
    rfl
  have p : (0:ℤ)< b*b := mul_self_pos.mpr w
  refine ⟨(b*b).toNat,by omega,C b*J,?_⟩
  unfold Represents
  rw [Polynomial.map_mul,map_C,z,←mul_assoc,←map_mul]
  change C ((b:ℚ)*b)*P=_
  rw [←Int.cast_mul,←Int.cast_natCast,Int.toNat_of_nonneg p.le]

#print axioms separate
#print axioms denominator
end
end SigmaRazorbill

/- The square base of an integral product has integral coefficients even with only one prime observation. -/

namespace SigmaRazorbill
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaIntegralPaths (Whole Models IntegralRow content_value)
open SigmaLattice (Represents)
open SigmaTurning (Frame start finish)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
variable {P Q : ℚ[X]} {F G : ℤ[X]}
variable {N K k n i j a q D E : ℕ} {Z : ℕ → Frame}
variable {R x y L : ℤ} {f : Fin 4 → ℤ}
local notation "ι" => Int.castRingHom ℚ

lemma base (pa : a.Prime) (pz : P.eval 0 = a) (w : Whole (P*Q^2)) : Whole Q := by
  obtain ⟨D,hD,F,e⟩ := denominator P
  obtain ⟨E,hE,G,b⟩ := denominator Q
  have r := dvd_content_iff_C_dvd.mpr (SigmaIntegralPaths.product e b w)
  rw [content_mul,sq G,content_mul,←sq] at r
  have m : F.content ∣ (D:ℤ)*a := by
    have h := SigmaIntegralPaths.content_value F ((0:ℕ):ℤ)
    rw [e.eval (t:=0) (x:=(a:ℤ)) (by simpa using pz)] at h
    exact h
  have d : (E:ℤ)^2 ∣ a*G.content^2 := by
    apply (mul_dvd_mul_iff_left (show (D:ℤ)≠0 by omega)).mp
    rw [←mul_assoc]
    exact r.trans (mul_dvd_mul_right m _)
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,
    Int.natAbs_natCast,Int.natAbs_natCast] at d
  apply SigmaIntegralPaths.cancel hE b
  rw [←dvd_content_iff_C_dvd,←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact separate pa d

lemma remove (w : Whole (P*Q^2)) (m : Models G Q) (h : Q.eval 0 = q)
    (d : F.map ι=C (x:ℚ)*P) (hx : x≠0) (hq : q.Prime) (b : |x|< q) :
    C x ∣ F := by
  obtain ⟨J,hJ⟩ := w
  have e : F*G^2=C x*J := by
    apply Polynomial.map_injective ι Int.cast_injective
    unfold Models at m
    rw [Polynomial.map_mul,Polynomial.map_pow,m,d,Polynomial.map_mul,map_C,hJ]
    change C (x:ℚ)*P*Q^2=C (x:ℚ)*(P*Q^2)
    ring
  have u := dvd_content_iff_C_dvd.mpr (show C x ∣ F*G^2 from ⟨J,e⟩)
  rw [content_mul,sq G,content_mul,←sq] at u
  have v : G.content ∣ (q:ℤ) := by
    have t := content_value G ((0:ℕ):ℤ)
    rw [m.one.eval (t:=0) (x:=(q:ℤ)) (by simpa using h)] at t
    simpa using t
  have t := u.trans (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd v 2))
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at t
  have c : q.Coprime x.natAbs := hq.coprime_iff_not_dvd.mpr (by
    intro l
    rw [← Int.natCast_natAbs] at b
    have r := Nat.le_of_dvd (Int.natAbs_pos.mpr hx) l
    omega)
  rw [←dvd_content_iff_C_dvd,←Int.natAbs_dvd_natAbs]
  exact (c.symm.pow_right 2).dvd_of_dvd_mul_right t

#print axioms base
#print axioms remove
end
end SigmaRazorbill

/- Clearing a normalized quadratic chart on an integral line. -/

namespace SigmaRazorbill
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaIntegralPaths (Whole Models IntegralRow content_value)
open SigmaLattice (Represents)
open SigmaTurning (Frame start finish)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
variable {P Q : ℚ[X]} {F G : ℤ[X]}
variable {N K k n i j a q D E : ℕ} {Z : ℕ → Frame}
variable {R x y L : ℤ} {f : Fin 4 → ℤ}
local notation "ι" => Int.castRingHom ℚ

lemma graph_identity (hx : x≠0) (f : Fin 4 → ℤ) (w : Models G Q) :
    ((cubic f).comp G).map ι=C (x:ℚ)*(graph x f).comp Q := by
  unfold graph
  have h : (x:ℚ)≠0 := by exact_mod_cast hx
  rw [Polynomial.map_comp,w,mul_comp,C_comp,mul_left_comm,←map_mul,
    mul_inv_cancel₀ h,map_one,mul_one]

lemma clear (h : F.map ι=C (x:ℚ)*P) (hx : x≠0) (d : C x∣F) : Whole P := by
  obtain ⟨G,rfl⟩ := d
  refine ⟨G,?_⟩
  rw [Polynomial.map_mul,map_C] at h
  exact mul_left_cancel₀ (C_ne_zero.mpr (by exact_mod_cast hx : (x:ℚ)≠0)) h

lemma origin (m : Model R q a x f) (e : Q.eval 0=q) :
    ((graph x f).comp Q).eval 0=a := by
  rw [eval_comp,e]
  simpa using m.point

lemma graph_div (m : Model R q a x f) (e : Q.eval 0=q)
    (w : Whole ((graph x f).comp Q*Q^2)) (pa : a.Prime) (pq : q.Prime)
    (hq : R^512<(q:ℤ)) :
    Whole Q ∧ Whole ((graph x f).comp Q) := by
  obtain ⟨G,hG⟩ := base pa (origin m e) w
  have h := graph_identity m.ne f hG
  exact ⟨⟨G,hG⟩,clear h m.ne (remove w hG e h m.ne pq (m.den.bound.trans_lt hq))⟩

def initial (q : ℕ) (x : ℤ) : ℤ[X] := C (q:ℤ)+C x*X

lemma start_div (m : Model R q a x f) :
    C x∣(cubic f).comp (initial q x) := by
  obtain ⟨G,h⟩ := X_sub_C_dvd_sub_C_eval (p:=cubic f) (a:=(q:ℤ))
  have l := congrArg (fun p : ℤ[X] => p.comp (initial q x)) h
  simp only [sub_comp,mul_comp,C_comp,X_comp,m.value] at l
  rw [initial,add_sub_cancel_left,map_mul] at l
  rw [initial]
  exact ⟨C (a:ℤ)+X*G.comp (C (q:ℤ)+C x*X),by linear_combination l⟩

#print axioms graph_identity
#print axioms clear
#print axioms origin
#print axioms graph_div
#print axioms initial
#print axioms start_div
end
end SigmaRazorbill

/- Normalize the state along an affine base and compute its leading coefficient. -/

namespace SigmaRazorbill
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaIntegralPaths (Whole Models IntegralRow content_value)
open SigmaLattice (Represents)
open SigmaTurning (Frame start finish)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
variable {P Q : ℚ[X]} {F G : ℤ[X]}
variable {N K k n i j a q D E : ℕ} {Z : ℕ → Frame}
variable {R x y L : ℤ} {f : Fin 4 → ℤ}
local notation "ι" => Int.castRingHom ℚ
variable {u v : ℚ} {s : ℕ → ℚ} {T : ℕ → ℚ[X]} {A Y : ℕ → ℕ} {m : ℕ}

def line (q : ℕ) (u : ℚ) := C (q:ℚ)+C u*X

def row (P : ℚ[X]) (q : ℕ) (u : ℚ) : Frame := (line q u,P.comp (line q u))

lemma degree (q : ℕ) (h : u≠0) : (line q u).natDegree=1 := by
  rw [line,natDegree_C_add,natDegree_C_mul_X _ h]

lemma evaluated (q : ℕ) (u t : ℚ) : (line q u).eval t=q+u*t := by
  simp [line]

lemma models (q : ℕ) (x : ℤ) : Models (initial q x) (line q (x:ℚ)) := by
  simp [Models,initial,line]

lemma lc (q : ℕ) (h : u≠0) : (line q u).leadingCoeff=u := by
  rw [leadingCoeff,degree _ h]
  simp [line,coeff_add]

lemma lead (n : P.natDegree=2) (h : u≠0) :
    (start (row P q u)).leadingCoeff=P.leadingCoeff*u^4 := by
  change (P.comp (line q u)*line q u^2).leadingCoeff=_
  rw [leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_comp (by rw [degree q h]; decide),
    lc q h,n]
  ring

lemma chart_lc (m : Model R q a x f) (n : (graph x f).natDegree=2) :
    (start (row (graph x f) q x)).leadingCoeff=((f 2*x^3:ℤ):ℚ) := by
  have e : (x:ℚ)≠0 := by exact_mod_cast m.ne
  have l : (graph x f).leadingCoeff=(f 2:ℚ)*(x:ℚ)⁻¹ := by
    rw [leadingCoeff,n,graph,coeff_mul_C,coeff_map]
    have j := SigmaAffineLift.cubic_coeff f 2
    change (cubic f).coeff 2=f 2 at j
    rw [j]
    rfl
  rw [lead n e,l]
  push_cast
  field_simp

#print axioms line
#print axioms row
#print axioms degree
#print axioms evaluated
#print axioms models
#print axioms lc
#print axioms lead
#print axioms chart_lc
end
end SigmaRazorbill

/- Start the path with a primitive base translation whose slope is the first denominator. -/

namespace SigmaRazorbill
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaIntegralPaths (Whole Models IntegralRow content_value)
open SigmaLattice (Represents)
open SigmaTurning (Frame start finish)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
variable {P Q : ℚ[X]} {F G : ℤ[X]}
variable {N K k n i j a q D E : ℕ} {Z : ℕ → Frame}
variable {R x y L : ℤ} {f : Fin 4 → ℤ}
local notation "ι" => Int.castRingHom ℚ
variable {u v : ℚ} {s : ℕ → ℚ} {T : ℕ → ℚ[X]} {A Y : ℕ → ℕ} {m : ℕ}

set_option exponentiation.threshold 5000

lemma bound (m : Model R q a x f) : |f 2*x^3| ≤ R^2048 := by
  rw [abs_mul,abs_pow]
  have := m.den.pos
  calc
    _ ≤ R^512*(R^512)^3 := mul_le_mul (m.coef 2).bound
      (pow_le_pow_left₀ (abs_nonneg x) m.den.bound 3) (by positivity) (by positivity)
    _ = _ := by rw [←pow_mul,←pow_add]

lemma whole_start {W : Frame} (h : Whole W.1) (g : Whole W.2) : Whole (start W) := by
  obtain ⟨F,u⟩ := h
  obtain ⟨G,v⟩ := g
  refine ⟨G*F^2,?_⟩
  rw [Polynomial.map_mul,Polynomial.map_pow,u,v]
  rfl

lemma whole_finish {W : Frame} (h : Whole W.1) (g : Whole W.2) : Whole (finish W) := by
  obtain ⟨F,u⟩ := h
  obtain ⟨G,v⟩ := g
  exact ⟨(G+1)*(F^2+F+1)-1,by simp [finish,u,v]⟩

lemma begin_at (m : Model R q a x f) :
    Whole (start (row (graph x f) q (x:ℚ))) := by
  have w := models q x
  exact whole_start ⟨_,w⟩ (clear (graph_identity m.ne f w) m.ne (start_div m))

lemma recover (m : Model R q a x f) (pa : a.Prime) (pq : q.Prime)
    (hq : R^2048 ≤ N) (j : N < q) (w : Whole (start (row (graph x f) q u))) :
    Whole (line q u) ∧ Whole ((graph x f).comp (line q u)) := by
  have b : R^512≤ R^2048 := pow_le_pow_right₀ m.den.lo (by decide)
  have t : (N:ℤ)< q := by exact_mod_cast j
  exact graph_div m (by simp [line]) w pa pq ((b.trans hq).trans_lt t)

#print axioms bound
#print axioms whole_start
#print axioms whole_finish
#print axioms begin_at
#print axioms recover
end
end SigmaRazorbill

/- Large prime values force primitive integer polynomials at every row. -/

namespace SigmaRazorbill
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaIntegralPaths (Whole Models IntegralRow content_value)
open SigmaLattice (Represents)
open SigmaTurning (Frame start finish)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
variable {P Q : ℚ[X]} {F G : ℤ[X]}
variable {N K k n i j a q D E : ℕ} {Z : ℕ → Frame}
variable {R x y L : ℤ} {f : Fin 4 → ℤ}
local notation "ι" => Int.castRingHom ℚ
variable {u v : ℚ} {s : ℕ → ℚ} {T : ℕ → ℚ[X]} {A Y : ℕ → ℕ} {m : ℕ}

lemma coprime (p : a.Prime) (h : L≠0) (g : |L|< a) :
    IsCoprime L (a:ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have t : a.Coprime L.natAbs := p.coprime_iff_not_dvd.mpr (by
    intro s
    rw [←Int.natCast_natAbs] at g
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr h) s
    omega)
  rw [Int.gcd,Int.natAbs_natCast]
  exact t.symm

lemma primitive (p : a.Prime) (h : L≠0) (g : |L|< a)
    (e : P.eval 0=a) (f : Models F P) (d : F.leadingCoeff ∣ L) :
    F.IsPrimitive := by
  have a₀ : F.content ∣ (a:ℤ) := by
    have t := content_value F ((0:ℕ):ℤ)
    rw [f.one.eval (t:=0) (x:=(a:ℤ)) (by simpa using e)] at t
    simpa using t
  have l := (content_dvd_coeff (p:=F) F.natDegree).trans d
  intro m v
  have n := dvd_content_iff_C_dvd.mpr v
  exact (coprime p h g).isUnit_of_dvd' (n.trans l) (n.trans a₀)

lemma integral {W : Frame} (pa : a.Prime) (pq : q.Prime) (h : L≠0)
    (g : |L|< a) (j : |L|< q) (b : W.1.eval 0=q) (e : W.2.eval 0=a)
    (v : (start W).leadingCoeff=L) (f : Models F W.1) (m : Models G W.2) :
    IntegralRow W L F G := by
  rw [start,leadingCoeff_mul,leadingCoeff_pow,f.lc,m.lc] at v
  have t : G.leadingCoeff*F.leadingCoeff^2=L := by exact_mod_cast v
  refine ⟨f,m,primitive pq h j b f ?_,primitive pa h g e m ?_,t⟩
  · exact dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : (2:ℕ)≠0)) _) (dvd_of_eq t)
  exact dvd_trans (dvd_mul_right _ _) (dvd_of_eq t)

#print axioms coprime
#print axioms primitive
#print axioms integral
end
end SigmaRazorbill

/- Construct a quartic site with the exact prime sample and residue conditions. -/

namespace SigmaRazorbill
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaIntegralPaths (Whole Models IntegralRow content_value)
open SigmaLattice (Represents)
open SigmaTurning (Frame start finish)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
variable {P Q : ℚ[X]} {F G : ℤ[X]}
variable {N K k n i j a q D E : ℕ} {Z : ℕ → Frame}
variable {R x y L : ℤ} {f : Fin 4 → ℤ}
local notation "ι" => Int.castRingHom ℚ
variable {u v : ℚ} {s : ℕ → ℚ} {T : ℕ → ℚ[X]} {A Y : ℕ → ℕ} {m : ℕ}
open SigmaHolly (Site)
open SigmaPetrel (Point)
open SigmaQuartic (Quartic)
open SigmaTurning (Record)

lemma bigger (hn : L≠0) (h : L.natAbs≤ N) (w : N< q) :
    |L|<(q:ℤ) ∧ |L|<(q:ℤ)^2 := by
  have t : |L|<(q:ℤ) := by rw [←Int.natCast_natAbs];exact_mod_cast h.trans_lt w
  have r := abs_pos.mpr hn
  exact ⟨t,by nlinarith⟩

lemma make {W : Frame} (pa : a.Prime) (pq : q.Prime) (h : L≠0) (m : L.natAbs≤ N)
    (g : N< a) (j : N< q) (b : W.1.eval 0=q) (e : W.2.eval 0=a)
    (v : (start W).leadingCoeff=L) (w : Whole W.1) (y : Whole W.2)
    (hq : q%3=2) (ha : a%12=1) (d : Quartic W) :
    ∃ z : Point L 0,z.F=W := by
  obtain ⟨F,f⟩ := w
  obtain ⟨G,r⟩ := y
  have f₁ := bigger h m g
  have f₂ := bigger h m j
  have i := integral pa pq h f₁.1 f₂.1 b e v f r
  have l : F.leadingCoeff ∣ L :=
    dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : (2:ℕ)≠0)) _) (dvd_of_eq i.product)
  have cop := (coprime pq h f₂.1).of_isCoprime_of_dvd_left l
  have a₀ := pa.two_le
  let x : Site L 0 W :=
    ⟨F,G,q,a,by omega,pq.ne_zero,Int.isCoprime_iff_gcd_eq_one.mp cop,d,i,
      by simpa [Record] using And.intro b e⟩
  have a₁ : a%3=1 := by omega
  exact ⟨⟨W,x,⟨hq,a₁⟩,pa,pq,f₁.2,f₂.2⟩,rfl⟩

lemma along (h : k≤ n) (p : Quintic N n A Y) (hq : R^2048 ≤ N)
    (w : Track k R (fun i => Y i) (fun i => A i) T s)
    (l : i≤ k) {v : ℚ}
    (e : Whole (start (row (T i) (Y i) v))) :
    Whole (row (T i) (Y i) v).1 ∧ Whole (row (T i) (Y i) v).2 := by
  obtain ⟨x,f,b,t⟩ := w.chart i l
  obtain ⟨pa,pq,_,_,_,_,j,_⟩ := p.1 i (l.trans h)
  rw [t] at e ⊢
  exact recover b pa pq hq j e

#print axioms bigger
#print axioms make
#print axioms along
end
end SigmaRazorbill

/- Transport each rational chart to a common affine parameter. -/

namespace SigmaRazorbill
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaIntegralPaths (Whole Models IntegralRow content_value)
open SigmaLattice (Represents)
open SigmaTurning (Frame start finish)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
variable {P Q : ℚ[X]} {F G : ℤ[X]}
variable {N K k n i j a q D E : ℕ} {Z : ℕ → Frame}
variable {R x y L : ℤ} {f : Fin 4 → ℤ}
local notation "ι" => Int.castRingHom ℚ
variable {u v : ℚ} {s : ℕ → ℚ} {T : ℕ → ℚ[X]} {A Y : ℕ → ℕ} {m : ℕ}
open SigmaHolly (Site)
open SigmaPetrel (Point)
open SigmaQuartic (Quartic)
open SigmaTurning (Record)

def velocity (s : ℕ → ℚ) (x : ℤ) (i : ℕ) := (x:ℚ)*(∏ j ∈ range i,s j)

def rows (Y : ℕ → ℕ) (T : ℕ → ℚ[X]) (s : ℕ → ℚ) (x : ℤ) (i : ℕ) :=
  row (T i) (Y i) (velocity s x i)

variable (w : Track k R (fun i => Y i) (fun i => A i) T s)
include w

lemma nonzero (d : x≠0) (l : i≤ k) : velocity s x i≠0 :=
  mul_ne_zero (by exact_mod_cast d)
    (prod_ne_zero_iff.mpr fun j h => w.ne j ((mem_range.mp h).trans_le l))

lemma step (x : ℤ) (l : i< k) :
    start (rows Y T s x (i+1))=finish (rows Y T s x i) := by
  apply Polynomial.funext
  intro u
  let a := velocity s x i
  have f : velocity s x (i+1) = a*s i := by rw [velocity,prod_range_succ,←mul_assoc];rfl
  simp only [rows,start,finish,row,eval_mul,eval_pow,eval_comp,eval_sub,eval_add,eval_one,evaluated,f]
  have t := w.fits i l (Y i+a*u)
  simp only [Int.cast_natCast] at t
  rw [show (s i*((Y i:ℚ)+a*u-Y i)+Y (i+1))=(Y (i+1):ℚ)+a*s i*u by ring] at t
  exact t.symm

lemma quartic (d : x≠0) (v : (T 0).natDegree=2) (l : i≤ k) :
    Quartic (rows Y T s x i) := by
  have u := degree (Y i) (nonzero w d l)
  refine ⟨u,?_⟩
  change ((T i).comp (line (Y i) (velocity s x i))).natDegree=2
  rw [natDegree_comp,u,w.degree l,v]

lemma path (d : x≠0) (v : (T 0).natDegree=2) :
    SigmaIntegralPaths.Path k (rows Y T s x) := by
  refine ⟨fun _ l => step w x l,?_⟩
  intro i l
  have t := quartic w d v l
  rw [t.linear,t.two]
  decide

#print axioms velocity
#print axioms rows
#print axioms nonzero
#print axioms step
#print axioms quartic
#print axioms path
end
end SigmaRazorbill

/- A single prime sample per index suffices to propagate integrality. -/

namespace SigmaRazorbill
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaIntegralPaths (Whole Models IntegralRow content_value)
open SigmaLattice (Represents)
open SigmaTurning (Frame start finish)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
variable {P Q : ℚ[X]} {F G : ℤ[X]}
variable {N K k n i j a q D E : ℕ} {Z : ℕ → Frame}
variable {R x y L : ℤ} {f : Fin 4 → ℤ}
local notation "ι" => Int.castRingHom ℚ
variable {u v : ℚ} {s : ℕ → ℚ} {T : ℕ → ℚ[X]} {A Y : ℕ → ℕ} {m : ℕ}
open SigmaHolly (Site)
open SigmaPetrel (Point)
open SigmaQuartic (Quartic)
open SigmaTurning (Record)
variable (w : Track k R (fun i => Y i) (fun i => A i) T s)
variable (b : Model R (Y 0) (A 0) x f) (t : T 0=graph x f)
include w b t

lemma carry (h : k≤ n) (p : Quintic N n A Y) (hq : R^2048 ≤ N) (l : i≤ k) :
    Whole (rows Y T s x i).1 ∧ Whole (rows Y T s x i).2 := by
  induction i with
  | zero =>
    apply along h p hq w l
    simp only [velocity,prod_range_zero,mul_one,t]
    exact begin_at b
  | succ i ih =>
    apply along h p hq w l
    rw [show start (row (T (i+1)) (Y (i+1)) (velocity s x (i+1))) =
        finish (rows Y T s x i) from step w x l]
    exact whole_finish (W:=rows Y T s x i) (ih (by omega)).1 (ih (by omega)).2

lemma fixed_lead (d : (T 0).natDegree=2) (l : i≤ k) :
    (start (rows Y T s x i)).leadingCoeff=((f 2*x^3:ℤ):ℚ) := by
  rw [(path w b.ne d).fixed l]
  simp only [rows,velocity,prod_range_zero,mul_one,t]
  exact chart_lc b (t ▸ d)

lemma positive (d : (T 0).natDegree=2) : f 2*x^3≠0 := by
  have l := fixed_lead w b t d (Nat.zero_le _)
  have a := quartic w b.ne d (Nat.zero_le _)
  have r : start (rows Y T s x 0)≠0 := by
    apply mul_ne_zero
    · intro h
      have e := a.two
      rw [h,natDegree_zero] at e
      contradiction
    apply pow_ne_zero
    intro h
    have e := a.linear
    rw [h,natDegree_zero] at e
    contradiction
  have v := leadingCoeff_ne_zero.mpr r
  rw [l] at v
  exact_mod_cast v

#print axioms carry
#print axioms fixed_lead
#print axioms positive
end
end SigmaRazorbill

/- Realize the path at one common sample with the required prime and size constraints. -/

namespace SigmaRazorbill
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaIntegralPaths (Whole Models IntegralRow content_value)
open SigmaLattice (Represents)
open SigmaTurning (Frame start finish)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
variable {P Q : ℚ[X]} {F G : ℤ[X]}
variable {N K k n i j a q D E : ℕ} {Z : ℕ → Frame}
variable {R x y L : ℤ} {f : Fin 4 → ℤ}
local notation "ι" => Int.castRingHom ℚ
variable {u v : ℚ} {s : ℕ → ℚ} {T : ℕ → ℚ[X]} {A Y : ℕ → ℕ} {m : ℕ}
open SigmaHolly (Site)
open SigmaPetrel (Point)
open SigmaQuartic (Quartic)
open SigmaTurning (Record)
variable (w : Track k R (fun i => Y i) (fun i => A i) T s)
variable (b : Model R (Y 0) (A 0) x f) (t : T 0=graph x f)
include w b t

lemma realize (h : k≤ n) (p : Quintic N n A Y) (hq : R^2048 ≤ N)
    (d : (T 0).natDegree=2) (l : i≤ k) :
    ∃ z : Point (f 2*x^3) 0,z.F = rows Y T s x i := by
  obtain ⟨pa,pq,_,ha,hy,a,y,_⟩ := p.1 i (l.trans h)
  obtain ⟨e,r⟩ := carry w b t h p hq l
  have v : (f 2*x^3).natAbs ≤ N := by
    have c := (bound b).trans hq
    rw [←Int.natCast_natAbs] at c
    exact_mod_cast c
  apply make pa pq (positive w b t d) v a y _ _ (fixed_lead w b t d l) e r hy ha
    (quartic w b.ne d l)
  · simp only [rows,row,evaluated,mul_zero,add_zero]
  simp only [rows,row,eval_comp,evaluated,mul_zero,add_zero]
  simpa only [Int.cast_natCast] using w.point l

lemma lift_all (h : k≤ n) (p : Quintic N n A Y) (hq : R^2048 ≤ N)
    (d : (T 0).natDegree=2) :
    ∃ X : ℕ → Point (f 2*x^3) 0,SigmaPetrel.Path X k := by
  choose X e using fun i => realize w b t h p hq d (min_le_right i k)
  refine ⟨X,fun i l => ?_⟩
  rw [e,e,min_eq_left l,min_eq_left l.le]
  exact step w x l

#print axioms realize
#print axioms lift_all
end
end SigmaRazorbill

/- A bounded power costs only an additive constant in the iterated logarithm. -/

namespace SigmaRazorbill
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaIntegralPaths (Whole Models IntegralRow content_value)
open SigmaLattice (Represents)
open SigmaTurning (Frame start finish)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
variable {P Q : ℚ[X]} {F G : ℤ[X]}
variable {N K k n i j a q D E : ℕ} {Z : ℕ → Frame}
variable {R x y L : ℤ} {f : Fin 4 → ℤ}
local notation "ι" => Int.castRingHom ℚ
variable {u v : ℚ} {s : ℕ → ℚ} {T : ℕ → ℚ[X]} {A Y : ℕ → ℕ} {m : ℕ}
open SigmaHolly (Site)
open SigmaPetrel (Point)
open SigmaQuartic (Quartic)
open SigmaTurning (Record)
open SigmaLoft (stride)
variable {links : ℕ → Change}

set_option exponentiation.threshold 5000 in
lemma logs (z : ℕ) :
    Nat.clog 2 (Nat.clog 2 (z^2048)) ≤ Nat.clog 2 (Nat.clog 2 z)+11 := by
  have h : 1<(2:ℕ) := by decide
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have e : Nat.clog 2 (z^2048) ≤ Nat.clog 2 z * 2048 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog h z) _
  exact e.trans (Nat.mul_le_mul_right 2048 (Nat.le_pow_clog h _))

theorem tracked : ∃ J : ℕ, ∀ {N k n : ℕ} {A Y : ℕ → ℕ} {R : ℤ}
    {T : ℕ → ℚ[X]} {s : ℕ → ℚ}, k≤ n → Quintic N n A Y → R^2048 ≤ (N:ℤ) →
    Track k R (fun i => Y i) (fun i => A i) T s → (T 0).natDegree=2 →
      k ≤ J + stride * Nat.clog 2 (Nat.clog 2 R.natAbs) := by
  obtain ⟨J,v⟩ := SigmaLoft.uniform
  refine ⟨J + stride * 11,?_⟩
  intro N k n A Y R T s h p hq w d
  obtain ⟨x,f,b,t⟩ := w.chart 0 (Nat.zero_le _)
  obtain ⟨X,u⟩ := lift_all w b t h p hq d
  have a : (f 2*x^3).natAbs ≤ R.natAbs^2048 := by
    have c := bound b
    rw [←Int.natCast_natAbs] at c
    rw [← Int.natAbs_pow]
    exact (show (f 2*x^3).natAbs ≤ (R^2048).natAbs by omega)
  apply (v u a).trans
  have e := Nat.mul_le_mul_left stride (logs R.natAbs)
  rw [mul_add] at e
  omega

#print axioms logs
#print axioms tracked
end
end SigmaRazorbill

/- Apply the quartic estimate to an actual chain of prime pairs. -/

namespace SigmaRazorbill
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaIntegralPaths (Whole Models IntegralRow content_value)
open SigmaLattice (Represents)
open SigmaTurning (Frame start finish)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
variable {P Q : ℚ[X]} {F G : ℤ[X]}
variable {N K k n i j a q D E : ℕ} {Z : ℕ → Frame}
variable {R x y L : ℤ} {f : Fin 4 → ℤ}
local notation "ι" => Int.castRingHom ℚ
variable {u v : ℚ} {s : ℕ → ℚ} {T : ℕ → ℚ[X]} {A Y : ℕ → ℕ} {m : ℕ}
open SigmaHolly (Site)
open SigmaPetrel (Point)
open SigmaQuartic (Quartic)
open SigmaTurning (Record)
open SigmaLoft (stride)
variable {links : ℕ → Change}

def Related (B q r : ℕ) : Prop :=
  ∃ u v d : ℤ, u ≠ 0 ∧ d ≠ 0 ∧ |u| ≤ B ∧ |v| ≤ B ∧ |d| ≤ B ∧ d*r = u*q+v

lemma Related.get (g : 8 ≤ D) (h : Related D i j) : ∃ e : Change,e.Link D i j := by
  obtain ⟨u,v,d,a,b,c,s,t,z⟩ := h
  have y : 8 ≤ (D:ℤ) := by exact_mod_cast g
  exact ⟨⟨u,v,d⟩,⟨y,by simpa using c⟩,⟨y,by simpa using s⟩,⟨y,by simpa using t⟩,a,b,z⟩

theorem uniform : ∃ J : ℕ, ∀ {N K D : ℕ} {A Y : ℕ → ℕ},
    Quintic N K A Y → 8≤ D → D^2048 ≤ N →
    (∀ i< K,Related D (Y i) (Y (i+1))) →
    (∃ i,i+2 ≤ K ∧ D^600*A i ≤ Y i^3) →
    K ≤ J + stride * Nat.clog 2 (Nat.clog 2 D) := by
  obtain ⟨J,v⟩ := tracked
  refine ⟨J+4,?_⟩
  intro N K D A Y p g b c a
  by_cases u : 4 ≤ K
  · obtain ⟨i,l,t⟩ := a
    let k := K-2
    have e : K=k+2 := by omega
    have l' : i ≤ k := by omega
    have d : 2 ≤ k := by omega
    have h : k ≤ K := by omega
    have hq : (D:ℤ)^2048≤ N := by exact_mod_cast b
    let _ : Nonempty Change := ⟨⟨0,0,0⟩⟩
    choose! links a using fun i (y : i< K) => (c i y).get g
    have r := p.toPath (by exact_mod_cast g : 8 ≤ (D:ℤ)) hq a
    rw [e] at r
    obtain ⟨T,w⟩ := r.lift
    have d₁ : (T 0).natDegree=2 :=
      le_antisymm (w.margin l' (by exact_mod_cast t)) (w.lower d)
    have m := v h p hq w d₁
    rw [Int.natAbs_natCast] at m
    omega
  omega

#print axioms Related
#print axioms Related.get
#print axioms uniform
end
end SigmaRazorbill

/- The remaining quintic case lies near the upper boundary at every interior sample. -/

namespace SigmaRazorbill
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaIntegralPaths (Whole Models IntegralRow content_value)
open SigmaLattice (Represents)
open SigmaTurning (Frame start finish)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
variable {P Q : ℚ[X]} {F G : ℤ[X]}
variable {N K k n i j a q D E : ℕ} {Z : ℕ → Frame}
variable {R x y L : ℤ} {f : Fin 4 → ℤ}
local notation "ι" => Int.castRingHom ℚ
variable {u v : ℚ} {s : ℕ → ℚ} {T : ℕ → ℚ[X]} {A Y : ℕ → ℕ} {m : ℕ}
open SigmaHolly (Site)
open SigmaPetrel (Point)
open SigmaQuartic (Quartic)
open SigmaTurning (Record)
open SigmaLoft (stride)
variable {links : ℕ → Change}

set_option exponentiation.threshold 5000 in
theorem band : ∃ J : ℕ, ∀ {N K D : ℕ} {A Y : ℕ → ℕ},
    Quintic N K A Y → 8≤ D → D^2048 ≤ N →
    (∀ i< K,Related D (Y i) (Y (i+1))) →
    J + stride * Nat.clog 2 (Nat.clog 2 D) < K →
    ∀ i,i+2 ≤ K → N^5 < D^600*(A i*Y i^2) ∧ Y i < D^120*N := by
  obtain ⟨J,v⟩ := uniform
  refine ⟨J,?_⟩
  intro N K D A Y p g b c a i l
  have t : Y i^3 < D^600*A i :=
    lt_of_not_ge fun z => a.not_ge (v p g b c ⟨i,l,z⟩)
  obtain ⟨_,pr,_,_,_,_,q,e⟩ := p.1 i (by omega)
  have k : Y i^5 < D^600*(A i*Y i^2) := by
    rw [show (5:ℕ)=3+2 by decide,pow_add,←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right t (pow_pos pr.pos 2)
  refine ⟨(Nat.pow_lt_pow_left q (by decide : (5:ℕ)≠0)).trans k,?_⟩
  by_contra! h
  have d := Nat.pow_le_pow_left h 5
  rw [mul_pow,←pow_mul] at d
  exact k.not_ge ((Nat.mul_le_mul_left _ e).trans d)

#print axioms band
end
end SigmaRazorbill
