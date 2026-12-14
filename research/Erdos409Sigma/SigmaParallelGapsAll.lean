import SigmaNearAll

/-! Replace several inputs by differences from earlier inputs in a single chart at infinity. -/

namespace SigmaParallelGaps
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear

variable {I A K : Type} [Field K] [CharZero K] [LinearOrder I] [Fintype I]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {F : ℕ → A → Option I → ℚ} {G : ℕ → A → ℚ} {B : Basis (Option I) K Ω[K⁄ℚ]}
variable {p : ℕ → Option I → ℕ} {v : Option I → K} {s : I → Option I}

def Before (s : I → Option I) := ∀ i j, s i=some j → j< i

def origin {T : Type} [Zero T] (s : I → Option I) (v : Option I → T) (j : I) :=
  (s j).elim 0 (fun i => v (some i))

def gaps {T : Type} [Sub T] [Zero T] (s : I → Option I) (v : Option I → T) (j : Option I) :=
  j.elim (v none) (fun i => v (some i) - origin s v i)

def ratioProd {T : Type} [Field T] (s : I → Option I) (v : Option I → T) :=
  ∏ i, v (some i) / gaps s v (some i)

theorem triangular (B : Basis (Option I) K Ω[K⁄ℚ]) (hb : ∀ j, B j=dlog ℚ (v j))
    (before : Before s) (nz : ∀ t, v t≠0) :
    B.det (fun t => dlog ℚ (gaps s v t))=ratioProd s v := by
  apply tri B _ _ (hb none).symm
  intro i j le
  let L := B.coord (some i)
  have z : L.compDer (D ℚ K) (origin s v j)=0 := by
    unfold origin
    cases e : s j with
    | none => exact map_zero _
    | some t =>
      have ne := (lt_of_lt_of_le (before j t e) le).ne
      apply SigmaFork.kill_var L (nz (some t))
      rw [←hb]
      simp [L,Basis.coord_apply,ne]
  rw [hb (some j),coord_ld,coord_ld,ld,ld]
  change L.compDer (D ℚ K) (v (some j)-origin s v j) / gaps s v (some j) =
    v (some j) / gaps s v (some j) * (L.compDer (D ℚ K) (v (some j)) / v (some j))
  rw [map_sub,z,sub_zero]
  field_simp [nz]

#print axioms triangular
end
end SigmaParallelGaps

/-! Transport simultaneous differences and their logarithmic determinant to an ultraproduct. -/

namespace SigmaParallelGaps
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear

variable {I A K : Type} [Field K] [CharZero K] [LinearOrder I] [Fintype I]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {F : ℕ → A → Option I → ℚ} {G : ℕ → A → ℚ} {B : Basis (Option I) K Ω[K⁄ℚ]}
variable {p : ℕ → Option I → ℕ} {v : Option I → K} {s : I → Option I}

omit [CharZero K] [LinearOrder I] [Fintype I] in
lemma carry_gaps (s : I → Option I) (ev : ∀ j, φ (v j)=N u (fun i => p i j)) (j : Option I) :
    φ (gaps s v j) = liftQ u (fun i => gaps s (castAt (p i)) j) := by
  cases j with
  | none => exact ev none
  | some j =>
    cases e : s j with
    | none =>
      simp only [gaps,Option.elim_some,origin,e,Option.elim_none,sub_zero]
      exact ev (some j)
    | some t =>
      simp only [gaps,Option.elim_some,origin,e,map_sub,ev,N,castAt]
      rfl

omit [CharZero K] [LinearOrder I] in
lemma carry_ratio (s : I → Option I) (ev : ∀ j, φ (v j)=N u (fun i => p i j)) :
    φ (ratioProd s v)=liftQ u (fun i => ratioProd s (castAt (p i))) := by
  have e : (fun i => ratioProd s (castAt (p i))) =
      ∏ j, (fun i => (p i (some j):ℚ)/gaps s (castAt (p i)) (some j)) := by
    funext i
    rw [Finset.prod_apply]
    rfl
  rw [ratioProd,map_prod,e,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [map_div₀,ev,carry_gaps s ev]
  change liftQ u (fun i => (p i (some j):ℚ))/liftQ u (fun i => gaps s (castAt (p i)) (some j)) =
    liftQ u ((fun i => (p i (some j):ℚ))/(fun i => gaps s (castAt (p i)) (some j)))
  simp only [liftQ,mk_div]

#print axioms carry_gaps
#print axioms carry_ratio
end
end SigmaParallelGaps

/-! Adjoin the archimedean chart to any finite family of logarithmic charts. -/

namespace SigmaParallelGaps
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear

variable {I A K : Type} [Field K] [CharZero K] [LinearOrder I] [Fintype I]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {F : ℕ → A → Option I → ℚ} {G : ℕ → A → ℚ} {B : Basis (Option I) K Ω[K⁄ℚ]}
variable {p : ℕ → Option I → ℕ} {v : Option I → K} {s : I → Option I}

def Increasing (s : I → Option I) (w : Option I → ℕ) :=
  ∀ j, origin s w j < w (some j)

omit [LinearOrder I] [Fintype I] in
lemma cast_gap {w : Option I → ℕ} (inc : Increasing s w) (j : I) :
    gaps s (castAt w) (some j)=((gaps s w (some j):ℕ):ℚ) := by
  change _ = ((w (some j)-origin s w j : ℕ):ℚ)
  rw [Nat.cast_sub (inc j).le]
  cases e : s j <;> simp only [gaps,origin,e,Option.elim_none,Option.elim_some,castAt,Nat.cast_zero]

theorem add_chart (z : Presented φ B F G)
    (hb : ∀ j, B j=dlog ℚ (v j)) (ev : ∀ j, φ (v j)=N u (fun i => p i j))
    (pos : ∀ i j, 0< p i j) (before : Before s) (inc : ∀ i, Increasing s (p i)) :
    Presented φ B (fun i => extra (F i) (gaps s (castAt (p i))))
      (fun i => extra (G i) (ratioProd s (castAt (p i)))) := by
  obtain ⟨f,g,ef,eg,r⟩ := z.charts
  have nz (i j) : castAt (p i) j≠0 := by unfold castAt;exact_mod_cast (pos i j).ne'
  have nv (l) : v l≠0 := (map_ne_zero φ).mp
    ((ev l).symm ▸ N_ne u (y:=fun i => p i l) (fun i => pos i l))
  have nd (i j) : gaps s (castAt (p i)) j≠0 := by
    cases j with
    | none => exact nz i none
    | some j =>
      rw [cast_gap (inc i)]
      exact_mod_cast (Nat.sub_pos_of_lt (inc i j)).ne'
  refine ⟨?_,?_,extra f (gaps s v),extra g (ratioProd s v),?_,?_,?_⟩
  · rintro i (_|c) j
    · exact nd i j
    exact z.fn i c j
  · rintro i (_|c)
    · exact Finset.prod_ne_zero_iff.mpr (fun j _ => div_ne_zero (nz i _) (nd i _))
    exact z.gn i c
  · rintro (_|c) j
    · exact carry_gaps s ev j
    exact ef c j
  · rintro (_|c)
    · exact carry_ratio s ev
    exact eg c
  · rintro (_|c)
    · exact triangular B hb before nv
    exact r c

#print axioms cast_gap
#print axioms add_chart
end
end SigmaParallelGaps

/-! The simultaneous gain is the logarithm of a product of original values divided by their gaps. -/

namespace SigmaParallelGaps
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear

variable {I A K : Type} [Field K] [CharZero K] [LinearOrder I] [Fintype I]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {F : ℕ → A → Option I → ℚ} {G : ℕ → A → ℚ} {B : Basis (Option I) K Ω[K⁄ℚ]}
variable {p : ℕ → Option I → ℕ} {v : Option I → K} {s : I → Option I}

def mass (w : Option I → ℕ) := ∏ i : I, w (some i)

omit [LinearOrder I] in
lemma mass_pos {w : Option I → ℕ} (inc : Increasing s w) :
    0< mass w ∧ 0< mass (gaps s w) :=
  ⟨Finset.prod_pos (fun i _ => lt_of_le_of_lt (Nat.zero_le _) (inc i)),
    Finset.prod_pos (fun i _ => Nat.sub_pos_of_lt (inc i))⟩

omit [LinearOrder I] in
lemma real_gain {w : Option I → ℕ} (inc : Increasing s w) (v : NumberField.InfinitePlace ℚ) :
    log ((Place.inf v).abv (ratioProd s (castAt w))) =
      log (mass w:ℝ)-log (mass (gaps s w):ℝ) := by
  have e : ratioProd s (castAt w) = (mass w:ℚ)/(mass (gaps s w):ℚ) := by
    unfold ratioProd mass
    rw [Finset.prod_div_distrib,Nat.cast_prod,Nat.cast_prod]
    congr 1
    exact Finset.prod_congr rfl fun j _ => cast_gap inc j
  have a := (mass_pos inc).1
  have b := (mass_pos inc).2
  rw [e,map_div₀,Real.log_div ((Place.inf v).abv.pos (by positivity)).ne'
    ((Place.inf v).abv.pos (by positivity)).ne',
    ← Int.cast_natCast (R:=ℚ) (mass w),← Int.cast_natCast (R:=ℚ) (mass (gaps s w)),
    inf_log,inf_log,Int.cast_natCast,Int.cast_natCast]

#print axioms mass_pos
#print axioms real_gain
end
end SigmaParallelGaps

/-! Combine one finite-place estimate with one additional chart at infinity. -/

namespace SigmaParallelGaps
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear

variable {A I : Type}

lemma boost {w d : ℕ} {F : A → I → ℚ} {G : A → ℚ}
    (s : Pays F G (benefit w d 1))
    (f : I → ℚ) (r : ℚ) {gain : ℝ}
    (at_inf : ∀ v : NumberField.InfinitePlace ℚ, log ((Place.inf v).abv r)=gain) :
    Pays (extra F f) (extra G r)
      (fun v => benefit w d 1 v+arch v gain) := by
  intro v
  cases v with
  | inf v =>
    refine ⟨none,?_⟩
    have p : penalty (.inf v) f=0 := le_antisymm (penalty_le ..) (penalty_nonneg ..)
    change _ ≤ log ((Place.inf v).abv r)-penalty (.inf v) f
    dsimp only
    rw [at_inf,p,sub_zero,arch_eq (by exact (show (Place.inf v).IsInf from rfl))]
    exact add_le_of_nonpos_left (support_inf w d v)
  | fin v =>
    obtain ⟨k,h⟩ := s (.fin v)
    refine ⟨some k,?_⟩
    dsimp only
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h;cases h)),add_zero]
    exact h

lemma collected [Finite I] [Finite A] {w d : ℕ} {F : A → I → ℚ} {G : A → ℚ}
    (dp : 0< d)
    (s : Pays F G (benefit w d 1))
    (f : I → ℚ) (r : ℚ) {gain : ℝ}
    (at_inf : ∀ v : NumberField.InfinitePlace ℚ, log ((Place.inf v).abv r)=gain)
    (nz : ∀ k i, extra F f k i ≠ 0) {L : ℝ}
    (h : ∀ sel : Place ℚ → Option A, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (extra G r (sel v))) - penalty v (extra F f (sel v))) ≤ L) :
    (log (w:ℝ)-log (rad d:ℝ))+gain≤ L := by
  have pick := boost s f r at_inf
  unfold SigmaNear.Pays at pick
  choose sel hs using pick
  have left := (support_mean w dp).add
    (hasMean_arch (P:=Place ℚ) gain)
  have right : HasMean (fun v : Place ℚ =>
      log (v.abv (extra G r (sel v)))-penalty v (extra F f (sel v)))
      (∑ᶠ v : Place ℚ, v.weight *
        (log (v.abv (extra G r (sel v)))-penalty v (extra F f (sel v)))) :=
    ⟨(finiteSupport_log _ sel).sub (finiteSupport_penalty nz sel),rfl⟩
  have step := (left.le right hs).trans (h sel)
  linarith only [cost_rad dp,step]

#print axioms boost
#print axioms collected
end
end SigmaParallelGaps

/-! A single finite-place cost and the savings from all earlier-coordinate differences. -/

namespace SigmaParallelGaps
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear

variable {I A K : Type} [Field K] [CharZero K] [LinearOrder I] [Fintype I]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {F : ℕ → A → Option I → ℚ} {G : ℕ → A → ℚ} {B : Basis (Option I) K Ω[K⁄ℚ]}
variable {p : ℕ → Option I → ℕ} {v : Option I → K} {s : I → Option I}

def net (s : I → Option I) (p : Option I → ℕ) (w d : ℕ) :=
  (log (w:ℝ)-log (rad d:ℝ))+(log (mass p:ℝ)-log (mass (gaps s p):ℝ))

theorem estimate [Fintype A] [Algebra.EssFiniteType ℚ K]
    (z : Presented φ B F G) (model : Model H φ)
    (hb : ∀ j, B j=dlog ℚ (v j)) (ev : ∀ j, φ (v j)=N u (fun i => p i j))
    (pos : ∀ i j, 0< p i j) (before : Before s) (inc : ∀ i, Increasing s (p i))
    {w d : ℕ → ℕ} (dp : ∀ i, 0< d i)
    (hs : ∀ i, SigmaNear.Pays (F i) (G i) (benefit (w i) (d i) 1))
    {ε : ℝ} (he : 0< ε) :
    ∀ᶠ i in u, net s (p i) (w i) (d i) ≤ charge ℚ ℚ+ε*H i := by
  have q := add_chart z hb ev pos before inc
  filter_upwards [q.bound model he] with i h
  exact collected (dp i) (hs i) _ _ (real_gain (inc i)) (q.fn i) h

omit [LinearOrder I] in
theorem positive {w d m : ℕ} {p : Option I → ℕ}
    (mp : 0< m) (wp : 0< w) (dp : 0< d) (inc : Increasing s p)
    (margin : m*(d*mass (gaps s p)) ≤ w*mass p) :
    log (m:ℝ) ≤ net s p w d := by
  have np := (mass_pos inc).1
  have gp := (mass_pos inc).2
  have z := log_le_nat (Nat.mul_pos mp (Nat.mul_pos dp gp)) margin
  have rd := log_le_nat (Nat.radical_pos d) (Nat.le_of_dvd dp UniqueFactorizationMonoid.radical_dvd_self)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at z
  unfold net rad
  linarith

#print axioms estimate
#print axioms positive
end
end SigmaParallelGaps
