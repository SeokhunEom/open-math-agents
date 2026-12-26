import SigmaParulaAll

/-! The local order table, quadratic spike relations, time bounds and chart selections at a quartic contact. -/

/- A scale for local coordinates in a valued field. The value group need not be discrete and the scale need not generate it. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]

structure Scale (K F Γ : Type*) [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ] where
  val : Valuation K Γ
  base : Γ
  pos : 0 < base
  small : base < 1
  res : K → F
  one : res 1=1
  add : ∀ {x y}, val x ≤ 1 → val y ≤ 1 → res (x+y)=res x+res y
  mul : ∀ {x y}, val x ≤ 1 → val y ≤ 1 → res (x*y)=res x*res y
  zero : ∀ {x}, val x ≤ 1 → (res x=0 ↔ val x < 1)

variable {v : Scale K F Γ} {x y : K} {i j : ℤ}

def Scale.Ge (v : Scale K F Γ) (x : K) (i : ℤ) := v.val x ≤ v.base^i
def Scale.At (v : Scale K F Γ) (x : K) (i : ℤ) := v.val x = v.base^i
def Scale.R (v : Scale K F Γ) (x : K) (r : F) := v.Ge x 0 ∧ v.res x=r

lemma Scale.At.ge (h : v.At x i) : v.Ge x i := le_of_eq h

lemma Scale.At.nz (h : v.At x i) : x≠0 := by
  intro e
  have r : v.val x=v.base^i := h
  rw [e,map_zero] at r
  exact zpow_ne_zero _ v.pos.ne' r.symm

lemma Scale.Ge.down (h : v.Ge x i) (p : j ≤ i) : v.Ge x j :=
  le_trans h ((zpow_right_strictAnti₀ v.pos v.small).antitone p)

lemma Scale.At.unique (h : v.At x i) (g : v.At x j) : i=j :=
  (zpow_right_strictAnti₀ v.pos v.small).injective (Eq.trans (Eq.symm h) g)

lemma Scale.Ge.le (h : v.Ge x 0) : v.val x ≤ 1 := by
  simpa only [Ge,zpow_zero] using h

lemma Scale.At.eq (h : v.At x 0) : v.val x=1 := by
  simpa only [At,zpow_zero] using h

lemma Scale.Ge.bound (h : v.Ge x i) (g : v.At x j) : i ≤ j :=
  (zpow_right_strictAnti₀ v.pos v.small).le_iff_ge.mp (le_trans (le_of_eq (Eq.symm g)) h)

lemma Scale.Ge.add (h : v.Ge x i) (g : v.Ge y i) : v.Ge (x+y) i :=
  (v.val.map_add x y).trans (max_le h g)

lemma Scale.Ge.sub (h : v.Ge x i) (g : v.Ge y i) : v.Ge (x-y) i :=
  (v.val.map_sub x y).trans (max_le h g)

lemma Scale.Ge.neg (h : v.Ge x i) : v.Ge (-x) i := by
  unfold Ge
  rw [v.val.map_neg]
  exact h

lemma Scale.At.neg (h : v.At x i) : v.At (-x) i := by
  unfold At
  rw [v.val.map_neg]
  exact h

#print axioms Scale.At.ge
#print axioms Scale.At.nz
#print axioms Scale.Ge.down
#print axioms Scale.At.unique
#print axioms Scale.Ge.le
#print axioms Scale.At.eq
#print axioms Scale.Ge.bound
#print axioms Scale.Ge.add
#print axioms Scale.Ge.sub
#print axioms Scale.Ge.neg
#print axioms Scale.At.neg

end
end SigmaQuarticLocal

/- Products, quotients and extraction of order from a power. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}

lemma Scale.Ge.mul (h : v.Ge x i) (g : v.Ge y j) : v.Ge (x*y) (i+j) := by
  unfold Ge
  rw [map_mul,zpow_add₀ v.pos.ne']
  exact mul_le_mul' h g

lemma Scale.At.mul (h : v.At x i) (g : v.At y j) : v.At (x*y) (i+j) := by
  unfold At at *
  rw [map_mul,h,g,zpow_add₀ v.pos.ne']

lemma Scale.At.inv (h : v.At x i) : v.At x⁻¹ (-i) := by
  unfold At at *
  rw [map_inv₀,h,zpow_neg]

lemma Scale.Ge.div (h : v.Ge x i) (g : v.At y j) : v.Ge (x/y) (i-j) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact h.mul g.inv.ge

lemma Scale.At.div (h : v.At x i) (g : v.At y j) : v.At (x/y) (i-j) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact h.mul g.inv

lemma Scale.Ge.pow (h : v.Ge x i) (n : ℕ) : v.Ge (x^n) (i*n) := by
  unfold Ge
  rw [map_pow,zpow_mul,zpow_natCast]
  exact pow_le_pow_left₀ zero_le h _

lemma Scale.At.pow (h : v.At x i) (n : ℕ) : v.At (x^n) (i*n) := by
  unfold At at *
  rw [map_pow,h,zpow_mul,zpow_natCast]

lemma Scale.At.root {n : ℕ} (h : v.At (x^n) (i*n)) (g : n≠0) : v.At x i := by
  unfold At at *
  rw [map_pow,zpow_mul,zpow_natCast] at h
  exact (pow_left_inj₀ zero_le zero_le g).mp h

lemma Scale.Ge.cancel (h : v.Ge (x*y) i) (g : v.At y j) : v.Ge x (i-j) := by
  have f := h.div g
  rwa [mul_div_cancel_right₀ _ g.nz] at f

lemma Scale.At.cancel (h : v.At (x*y) i) (g : v.At y j) : v.At x (i-j) := by
  have f := h.div g
  rwa [mul_div_cancel_right₀ _ g.nz] at f

#print axioms Scale.Ge.mul
#print axioms Scale.At.mul
#print axioms Scale.At.inv
#print axioms Scale.Ge.div
#print axioms Scale.At.div
#print axioms Scale.Ge.pow
#print axioms Scale.At.pow
#print axioms Scale.At.root
#print axioms Scale.Ge.cancel
#print axioms Scale.At.cancel

end
end SigmaQuarticLocal

/- Reduction of integral elements and testing whether a reduction is nonzero. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}

lemma Scale.Ge.red (h : v.Ge x 0) : v.R x (v.res x) := ⟨h,rfl⟩

lemma Scale.Ge.drop (h : v.Ge x i) (p : 0< i) : v.R x 0 :=
  ⟨h.down p.le,(v.zero (h.down p.le).le).mpr (lt_of_le_of_lt h
    (zpow_lt_one₀ v.pos v.small p))⟩

lemma Scale.R.ge (h : v.R x u) : v.Ge x 0 := h.1
lemma Scale.R.eq (h : v.R x u) : v.res x=u := h.2

lemma Scale.R.same (h : v.R x u) (e : v.R x r) : u=r := h.2.symm.trans e.2
lemma Scale.R.unique (h : v.R x u) (e : v.R y r) (a : x=y) : u=r := by
  subst y
  exact h.same e

lemma Scale.R.unit (h : v.R x u) (p : u≠0) : v.At x 0 := by
  apply le_antisymm h.1
  rw [zpow_zero]
  exact le_of_not_gt (fun g => p (h.2.symm.trans ((v.zero h.ge.le).mpr g)))

lemma Scale.At.res (h : v.At x 0) : v.res x≠0 := by
  rw [Ne,v.zero h.ge.le,h.eq]
  exact lt_irrefl _

lemma Scale.R.ne (h : v.R x u) (p : v.At x 0) : u≠0 := h.2 ▸ p.res

lemma Scale.Ge.or (h : v.Ge x 0) : v.At x 0 ∨ v.R x 0 := by
  by_cases a : v.res x=0
  · exact .inr ⟨h,a⟩
  exact .inl (h.red.unit a)

lemma Scale.R.add (h : v.R x u) (g : v.R y r) : v.R (x+y) (u+r) :=
  ⟨h.ge.add g.ge,(v.add h.ge.le g.ge.le).trans (congrArg₂ (·+·) h.eq g.eq)⟩

lemma Scale.R.mul (h : v.R x u) (g : v.R y r) : v.R (x*y) (u*r) :=
  ⟨h.ge.mul g.ge,(v.mul h.ge.le g.ge.le).trans (congrArg₂ (·*·) h.eq g.eq)⟩

lemma Scale.rzero (v : Scale K F Γ) : v.R 0 0 := by
  have g : v.Ge 0 1 := by unfold Ge;rw [map_zero];exact zero_le
  exact g.drop (by decide)

lemma Scale.rone (v : Scale K F Γ) : v.R 1 1 :=
  ⟨by unfold Ge;rw [map_one,zpow_zero],v.one⟩

lemma Scale.R.neg (h : v.R x u) : v.R (-x) (-u) := by
  have e := (h.ge.neg.red.add h).unique v.rzero (neg_add_cancel _)
  exact ⟨h.ge.neg,eq_neg_of_add_eq_zero_left e⟩

lemma Scale.R.sub (h : v.R x u) (g : v.R y r) : v.R (x-y) (u-r) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add g.neg

#print axioms Scale.Ge.red
#print axioms Scale.Ge.drop
#print axioms Scale.R.ge
#print axioms Scale.R.eq
#print axioms Scale.R.same
#print axioms Scale.R.unique
#print axioms Scale.R.unit
#print axioms Scale.At.res
#print axioms Scale.R.ne
#print axioms Scale.Ge.or
#print axioms Scale.R.add
#print axioms Scale.R.mul
#print axioms Scale.rzero
#print axioms Scale.rone
#print axioms Scale.R.neg
#print axioms Scale.R.sub

end
end SigmaQuarticLocal

/- Integer constants, powers, and division by a unit in the residue calculus. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}

lemma Scale.R.pow (h : v.R x u) (n : ℕ) : v.R (x^n) (u^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact v.rone
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

lemma Scale.R.inv (h : v.R x u) (p : u≠0) : v.R x⁻¹ u⁻¹ := by
  have z := h.unit p
  have t : v.Ge x⁻¹ 0 := z.inv.ge
  have i := (t.red.mul h).unique v.rone (inv_mul_cancel₀ z.nz)
  exact ⟨t,(eq_inv_of_mul_eq_one_left i)⟩

lemma Scale.R.div (h : v.R x u) (e : v.R y r) (p : r≠0) : v.R (x/y) (u/r) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (e.inv p)

lemma Scale.rnat (v : Scale K F Γ) (n : ℕ) : v.R n n := by
  induction n with
  | zero => rw [Nat.cast_zero,Nat.cast_zero];exact v.rzero
  | succ n ih => rw [Nat.cast_succ,Nat.cast_succ];exact ih.add v.rone

lemma Scale.rint (v : Scale K F Γ) (n : ℤ) : v.R n n := by
  cases n with
  | ofNat n => simpa using v.rnat n
  | negSucc n => simpa using (v.rnat (n+1)).neg

lemma Scale.rtwo (v : Scale K F Γ) : v.R 2 2 := by simpa using v.rnat 2
lemma Scale.rthree (v : Scale K F Γ) : v.R 3 3 := by simpa using v.rnat 3
lemma Scale.rfour (v : Scale K F Γ) : v.R 4 4 := by simpa using v.rnat 4

lemma Scale.aone (v : Scale K F Γ) : v.At 1 0 := v.rone.unit one_ne_zero
lemma Scale.atwo [CharZero F] (v : Scale K F Γ) : v.At 2 0 := v.rtwo.unit (by norm_num)
lemma Scale.athree [CharZero F] (v : Scale K F Γ) : v.At 3 0 := v.rthree.unit (by norm_num)
lemma Scale.afour [CharZero F] (v : Scale K F Γ) : v.At 4 0 := v.rfour.unit (by norm_num)

#print axioms Scale.R.pow
#print axioms Scale.R.inv
#print axioms Scale.R.div
#print axioms Scale.rnat
#print axioms Scale.rint
#print axioms Scale.rtwo
#print axioms Scale.rthree
#print axioms Scale.rfour
#print axioms Scale.aone
#print axioms Scale.atwo
#print axioms Scale.athree
#print axioms Scale.afour

end
end SigmaQuarticLocal

/- For two unequal orders the smaller order determines their sum. Terms of positive order do not change an integral residue. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}

lemma Scale.At.plus (h : v.At x i) (e : v.Ge y j) (t : i< j) : v.At (x+y) i := by
  have f : v.val y < v.base^i := lt_of_le_of_lt e (zpow_right_strictAnti₀ v.pos v.small t)
  apply le_antisymm (h.ge.add (e.down t.le))
  have z : v.base^i ≤ max (v.val (x+y)) (v.val y) := by
    have a := v.val.map_sub (x+y) y
    rw [add_sub_cancel_right] at a
    exact le_trans (le_of_eq (Eq.symm h)) a
  exact (le_max_iff.mp z).resolve_right f.not_ge

lemma Scale.At.minus (h : v.At x i) (e : v.Ge y j) (t : i< j) : v.At (x-y) i := by
  rw [sub_eq_add_neg]
  exact h.plus e.neg t

lemma Scale.Ge.stable (h : v.Ge (x-y) i) (t : 0< i) (q : v.R y u) : v.R x u := by
  simpa only [sub_add_cancel,zero_add] using (h.drop t).add q

lemma Scale.R.cast (h : v.R x u) (e : x=y) (p : u=r) : v.R y r := e ▸ p ▸ h

lemma Scale.Ge.cast (h : v.Ge x i) (e : x=y) : v.Ge y i := e ▸ h
lemma Scale.At.cast (h : v.At x i) (e : x=y) : v.At y i := e ▸ h

lemma Scale.At.nonneg (h : v.At x i) (t : 0≤ i) : v.Ge x 0 := h.ge.down t

lemma Scale.At.zero_res (h : v.At x i) (t : 0< i) : v.R x 0 := h.ge.drop t

lemma Scale.At.val_ne (h : v.At x i) (q : v.Ge x j) (p : i< j) : False :=
  p.not_ge (q.bound h)

lemma Scale.At.left (h : v.At (x*y) i) (e : v.At x j) : v.At y (i-j) :=
  (h.cast (mul_comm _ _)).cancel e

lemma Scale.Ge.left (h : v.Ge (x*y) i) (e : v.At x j) : v.Ge y (i-j) :=
  (h.cast (mul_comm _ _)).cancel e

#print axioms Scale.At.plus
#print axioms Scale.At.minus
#print axioms Scale.Ge.stable
#print axioms Scale.R.cast
#print axioms Scale.Ge.cast
#print axioms Scale.At.cast
#print axioms Scale.At.nonneg
#print axioms Scale.At.zero_res
#print axioms Scale.At.val_ne
#print axioms Scale.At.left
#print axioms Scale.Ge.left

end
end SigmaQuarticLocal

/- Rational coordinates of a quartic path and the equations imposed by one contact. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}

structure Row (K : Type*) where
  b : K
  l : K
  k : K
  q : K
  w : K
  m : K

def Row.Z (A : Row K) := 2*A.w+1
def Row.D (A : Row K) := A.w^2+A.w+1
def Row.U (A : Row K) := A.b*A.D^2
def Row.X (A : Row K) := A.U⁻¹
def Row.T (A : Row K) := A.q-A.w
def Row.sample (A : Row K) := A.b*A.q^2+A.l*A.q+A.k+1
def Row.vertex (A : Row K) := A.k-A.l^2/(4*A.b)
def Row.ratio (A : Row K) := A.l^2/(A.b*A.k)

structure Basic (A : Row K) : Prop where
  b : A.b≠0
  d : A.D≠0
  m : A.m≠0
  slope : (A.l+2*A.b*A.w)*A.D^2= -A.Z
  constant : (A.k+1-A.b*A.w^2)*A.D^2=A.w*A.Z+A.D

structure Step (A B : Row K) : Prop extends Basic A where
  lead : B.b*A.m^4=A.b
  axis : B.l*A.m^3*A.D^2=A.Z*(A.U-1)
  last : B.k*A.m^2*A.D^2=(A.U-3)*A.D+3
  touch : A.m*A.T=B.q

variable {A B : Row K}

lemma Row.identity (A : Row K) : A.Z^2+3=4*A.D := by unfold Z D;ring

lemma Basic.mass (h : Basic A) : A.U≠0 := mul_ne_zero h.b (pow_ne_zero _ h.d)

lemma Basic.sample (h : Basic A) :
    A.sample*A.D^2=A.U*A.T^2-A.Z*A.T+A.D := by
  unfold Row.sample Row.T Row.U
  linear_combination A.q*h.slope+h.constant

lemma Basic.first (h : Basic A) : A.l/A.b= -2*A.w-A.Z*A.X := by
  unfold Row.X Row.U
  have e := h.b
  have f := h.d
  field_simp
  linear_combination h.slope

lemma Step.first (h : Step A B) : B.l*A.m^3/A.b=A.Z*(1-A.X) := by
  unfold Row.X Row.U
  have e := h.b
  have f := h.d
  field_simp
  simpa only [Row.U] using h.axis

lemma Step.next_ne (h : Step A B) : B.b≠0 := by
  intro g
  have e := h.lead
  rw [g,zero_mul] at e
  exact h.toBasic.b e.symm

#print axioms Row.identity
#print axioms Basic.mass
#print axioms Basic.sample
#print axioms Basic.first
#print axioms Step.first
#print axioms Step.next_ne

end
end SigmaQuarticLocal

/- Orders of the contact coordinate, its norm and its derivative. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}

lemma z_res (w : v.R A.w u) : v.R A.Z (2*u+1) := (v.rtwo.mul w).add v.rone

lemma d_res (w : v.R A.w u) : v.R A.D (u^2+u+1) :=
  ((w.pow 2).add w).add v.rone

lemma z_int (w : v.Ge A.w 0) : v.Ge A.Z 0 := (z_res w.red).ge
lemma d_int (w : v.Ge A.w 0) : v.Ge A.D 0 := (d_res w.red).ge

lemma relation (z : v.R A.Z u) (d : v.R A.D r) : u^2+3=4*r :=
  ((z.pow 2).add v.rthree).unique (v.rfour.mul d) A.identity

lemma axis_unit [CharZero F] (w : v.Ge A.w 0) (d : v.R A.D 0) : v.At A.Z 0 := by
  apply (z_int w).red.unit
  intro e
  have i := relation (z_int w).red d
  rw [e] at i
  norm_num at i

lemma norm_unit [CharZero F] (w : v.Ge A.w 0) (z : v.R A.Z 0) : v.At A.D 0 := by
  apply (d_int w).red.unit
  intro e
  have i := relation z (d_int w).red
  rw [e] at i
  norm_num at i

lemma Scale.At.changeOrder (h : v.At x i) (e : i=j) : v.At x j := e ▸ h
lemma Scale.Ge.changeOrder (h : v.Ge x i) (e : i=j) : v.Ge x j := e ▸ h

lemma pole [CharZero F] (w : v.At A.w (-i)) (p : 0< i) :
    v.At A.Z (-i) ∧ v.At A.D (-2*i) := by
  constructor
  · exact ((v.atwo.mul w).plus v.rone.ge (by omega)).changeOrder (by omega)
  have h := ((w.pow 2).plus w.ge (by omega)).plus v.rone.ge (by omega)
  exact h.changeOrder (by omega)

lemma integral (h : Step A B) (m : v.At A.m i) (t : i≤0)
    (a : v.Ge A.q 0) (b : v.Ge B.q 0) : v.Ge A.w 0 := by
  have e : v.Ge A.T (0-i) := ((b.cast h.touch.symm).left m)
  exact (a.sub (e.down (by omega))).cast (by unfold Row.T;ring)

lemma rising (h : Step A B) (m : v.At A.m i) (t : 0< i)
    (a : v.Ge A.q 0) (b : v.At B.q 0) : v.At A.w (-i) := by
  have f := (b.cast h.touch.symm).left m
  have e := f.neg.plus a (by omega)
  exact (e.cast (show -A.T + A.q=A.w by unfold Row.T;ring)).changeOrder (by omega)

#print axioms z_res
#print axioms d_res
#print axioms z_int
#print axioms d_int
#print axioms relation
#print axioms axis_unit
#print axioms norm_unit
#print axioms Scale.At.changeOrder
#print axioms Scale.Ge.changeOrder
#print axioms pole
#print axioms integral
#print axioms rising

end
end SigmaQuarticLocal

/- A stationary pole of the leading coefficient forces the norm to have exact order two. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}

lemma high_norm (h : Basic A) (t : v.At A.T 0) (w : v.Ge A.w 0)
    (s : v.Ge A.sample 0) (b : v.At A.b (-4)) : v.R A.D 0 := by
  rcases (d_int w).or with p|p
  · have c := s.mul (p.pow 2).ge
    have i := c.add (((z_int w).mul t.ge).sub p.ge)
    have a := i.cast (show A.sample*A.D^2+(A.Z*A.T-A.D)=A.U*A.T^2 by
      linear_combination h.sample)
    exact (((b.mul (p.pow 2)).mul (t.pow 2)).val_ne a (by decide)).elim
  exact p

lemma high_stationary [CharZero F] (h : Basic A) (t : v.At A.T 0) (w : v.Ge A.w 0)
    (s : v.Ge A.sample 0) (b : v.At A.b (-4)) : v.At A.D 2 ∧ v.At A.Z 0 ∧ v.At A.U 0 := by
  have d := high_norm h t w s b
  have z := axis_unit w d
  have a := ((s.red.mul (d.pow 2)).add ((z.ge.red.mul t.ge.red).sub d)).cast
    (show A.sample*A.D^2+(A.Z*A.T-A.D)=A.U*A.T^2 by linear_combination h.sample) rfl
  have e : v.At A.U 0 := (a.unit (by simpa using mul_ne_zero z.res t.res)).cancel (t.pow 2)
  have g : v.At (A.D^2) 4 := Scale.At.left (x:=A.b) (y:=A.D^2) e b
  exact ⟨Scale.At.root (i:=2) g (by decide),z,e⟩

lemma fall_identity (h : Basic A) :
    A.D*(1-(A.sample-A.b*A.T^2)*A.D)=A.Z*A.T := by
  have e := h.sample
  unfold Row.U at e
  linear_combination -e

lemma high_drop [CharZero F] (h : Basic A) (t : v.At A.T 2) (w : v.Ge A.w 0)
    (s : v.Ge A.sample 0) (b : v.At A.b (-4)) :
    v.At A.D 0 ∨ (v.At A.D 2 ∧ v.At A.Z 0 ∧ v.At A.U 0) := by
  rcases (d_int w).or with p|p
  · exact .inl p
  have z := axis_unit w p
  have g : v.Ge (A.sample-A.b*A.T^2) 0 := s.sub (b.mul (t.pow 2)).ge
  have k := (v.rone.sub (g.red.mul p)).unit (by simp)
  have e := ((z.mul t).cast (fall_identity h).symm).cancel k
  exact .inr ⟨e,z,b.mul (e.pow 2)⟩

#print axioms high_norm
#print axioms high_stationary
#print axioms fall_identity
#print axioms high_drop

end
end SigmaQuarticLocal

/- At a stationary zero the derivative is small. At an inactive row the contact norm is a unit. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}

lemma stationary [CharZero F] (h : Basic A) (w : v.Ge A.w 0)
    (b : v.At A.b 4) (l : v.Ge A.l 2) : v.Ge A.Z 2 ∧ v.At A.D 0 := by
  have e : v.Ge (A.l+2*A.b*A.w) 2 := l.add (((v.rtwo.ge.mul b.ge).mul w).down (by decide))
  have d := (e.mul ((d_int w).pow 2)).cast h.slope
  have a : v.Ge A.Z 2 := d.neg.cast (neg_neg _)
  exact ⟨a,norm_unit w (a.drop (by decide))⟩

lemma inactive [CharZero F] (h : Basic A) (w : v.Ge A.w 0)
    (b : v.At A.b 0) (l : v.Ge A.l 0) : v.At A.D 0 := by
  rcases (d_int w).or with p|p
  · exact p
  have z := axis_unit w p
  have g := (l.add ((v.rtwo.ge.mul b.ge).mul w)).red
  have j := (g.mul (p.pow 2)).unique (z.ge.red.neg) h.slope
  exact (z.res (by simpa using j.symm)).elim

lemma ascending [CharZero F] (h : Step A B) (b : v.At A.b 4)
    (a : v.Ge A.q 0) (d : v.At B.q 0) (m : v.At A.m i) (g : 0< i) :
    v.At A.w (-i) ∧ v.At A.Z (-i) ∧ v.At A.D (-2*i) ∧ v.At A.U (4-4*i) := by
  have j := rising h m g a d
  obtain ⟨z,e⟩ := pole j g
  exact ⟨j,z,e,(b.mul (e.pow 2)).changeOrder (by omega)⟩

lemma next_order (h : Step A B) (b : v.At A.b i) (m : v.At A.m j) :
    v.At B.b (i-4*j) :=
  ((b.cast h.lead.symm).cancel (m.pow 4)).changeOrder (by omega)

#print axioms stationary
#print axioms inactive
#print axioms ascending
#print axioms next_order

end
end SigmaQuarticLocal

/- The seven cases of the local order table. The entry in the derivative column is a lower bound. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ}
variable {A B C : Row K}

inductive Kind
  | N | R | F | L | S | V | T
  deriving DecidableEq

def Kind.b : Kind → ℤ
  | .N | .R | .F => -4
  | .L | .S | .V => 4
  | .T => 0

def Kind.m : Kind → ℤ
  | .R | .F => -2
  | .S => 2
  | .V => 1
  | _ => 0

def Kind.d : Kind → ℤ
  | .N | .R => 2
  | .S => -4
  | .V => -2
  | _ => 0

def Kind.z : Kind → ℤ
  | .L => 2
  | .S => -2
  | .V => -1
  | _ => 0

def Kind.w (c : Kind) : ℤ := min 0 (-c.m)
def Kind.mass (c : Kind) : ℤ := c.b+2*c.d
def Kind.out (c : Kind) : ℤ := c.b-4*c.m

structure Cell (v : Scale K F Γ) (A : Row K) (g : Kind) : Prop extends Basic A where
  coeff : v.At A.b g.b
  slopeOrder : v.At A.m g.m
  norm : v.At A.D g.d
  contact : v.Ge A.w g.w
  deriv : v.Ge A.Z g.z
  qInt : v.Ge A.q 0
  sampleInt : v.Ge A.sample 0
  distance : g≠.T → v.At A.T (-g.m)

variable {g : Kind}

lemma Cell.weight (c : Cell v A g) : v.At A.U g.mass :=
  (c.coeff.mul (c.norm.pow 2)).changeOrder (by unfold Kind.mass;omega)

lemma Cell.recip (c : Cell v A g) : v.At A.X (-g.mass) := c.weight.inv

lemma Cell.next (c : Cell v A g) (e : Step A B) : v.At B.b g.out :=
  next_order e c.coeff c.slopeOrder

lemma Cell.next_kind {l : Kind} (c : Cell v A g) (e : Step A B) (j : Cell v B l) :
    g.out=l.b := (c.next e).unique j.coeff

lemma Cell.axis [CharZero F] (c : Cell v A g) (e : g=.N ∨ g=.R) : v.At A.Z 0 := by
  rcases e with rfl|rfl <;> exact axis_unit c.contact (c.norm.zero_res (by decide))

#print axioms Cell.weight
#print axioms Cell.recip
#print axioms Cell.next
#print axioms Cell.next_kind
#print axioms Cell.axis

end
end SigmaQuarticLocal

/- From the leading coefficient, the slope order, the derivative guard and integral samples to the full table. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}

def Move (v : Scale K F Γ) (A : Row K) :=
  (v.At A.b (-4) ∧ (v.At A.m 0 ∨ v.At A.m (-2))) ∨
  (v.At A.b 4 ∧ (v.At A.m 0 ∨ v.At A.m 1 ∨ v.At A.m 2)) ∨
  (v.At A.b 0 ∧ v.At A.m 0)

structure Ready (v : Scale K F Γ) (A B : Row K) : Prop extends Step A B where
  move : Move v A
  qi : v.Ge A.q 0
  qo : v.Ge B.q 0
  qo' : ¬v.At A.b 0 → v.At B.q 0
  sampleInt : v.Ge A.sample 0
  low : v.At A.b 4 → v.Ge A.l 2
  equal : v.At A.b 0 → v.Ge A.l 0

lemma Ready.dist (h : Ready v A B) (b : v.At A.b i) (p : i≠0)
    (m : v.At A.m j) : v.At A.T (-j) :=
  (((h.qo' (fun e => p (b.unique e))).cast h.touch.symm).left m).changeOrder (by omega)

theorem Ready.classify [CharZero F] (h : Ready v A B) : ∃ g, Cell v A g := by
  have e := h.toStep
  have f := e.toBasic
  rcases h.move with ⟨b,m|m⟩|⟨b,m|m|m⟩|⟨b,m⟩
  · have w := integral e m (by decide) h.qi h.qo
    have t := h.dist b (by decide) m
    obtain ⟨d,z,_⟩ := high_stationary f t w h.sampleInt b
    exact ⟨.N,f,b,m,d,w,z.ge,h.qi,h.sampleInt,fun _ => t⟩
  · have w := integral e m (by decide) h.qi h.qo
    have t := h.dist b (by decide) m
    rcases high_drop f t w h.sampleInt b with d|⟨d,z,_⟩
    · exact ⟨.F,f,b,m,d,w,z_int w,h.qi,h.sampleInt,fun _ => t⟩
    exact ⟨.R,f,b,m,d,w,z.ge,h.qi,h.sampleInt,fun _ => t⟩
  · have w := integral e m (by decide) h.qi h.qo
    obtain ⟨z,d⟩ := stationary f w b (h.low b)
    exact ⟨.L,f,b,m,d,w,z,h.qi,h.sampleInt,fun _ => h.dist b (by decide) m⟩
  · have t := h.dist b (by decide) m
    have q := h.qo' (fun g => (by decide : (4:ℤ)≠0) (b.unique g))
    obtain ⟨w,z,d,_⟩ := ascending e b h.qi q m (by decide)
    exact ⟨.V,f,b,m,d,w.ge,z.ge,h.qi,h.sampleInt,fun _ => t⟩
  · have t := h.dist b (by decide) m
    have q := h.qo' (fun g => (by decide : (4:ℤ)≠0) (b.unique g))
    obtain ⟨w,z,d,_⟩ := ascending e b h.qi q m (by decide)
    exact ⟨.S,f,b,m,d,w.ge,z.ge,h.qi,h.sampleInt,fun _ => t⟩
  have w := integral e m (by decide) h.qi h.qo
  have d := inactive f w b (h.equal b)
  exact ⟨.T,f,b,m,d,w,z_int w,h.qi,h.sampleInt,fun z => (z rfl).elim⟩

#print axioms Ready.dist
#print axioms Ready.classify

end
end SigmaQuarticLocal

/- At the last active row the linear coefficient gains a further order. A regular drop immediately before it has weight congruent to one. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}
variable {g f : Kind}

lemma Cell.high_contact (h : Cell v A g) (p : 0< g.m) : v.At A.w (-g.m) := by
  have t := h.distance (by intro i;subst g;exact (by decide : ¬(0:ℤ)< Kind.T.m) p)
  exact (t.neg.plus h.qInt (by omega)).cast (by unfold Row.T;ring)

lemma Cell.high_deriv [CharZero F] (h : Cell v A g) (p : 0< g.m) :
    v.At A.Z (-g.m) := (pole (h.high_contact p) p).1

lemma Cell.linear_end (h : Cell v A .V) : v.Ge A.l 3 := by
  have q := (h.deriv.neg.cast h.slope.symm).cancel (h.norm.pow 2)
  have t := (v.rtwo.ge.mul h.coeff.ge).mul h.contact
  exact (q.sub t).cast (add_sub_cancel_right _ _)

lemma Cell.linear_low (h : Cell v A .L) : v.Ge A.l 2 := by
  have q := (h.deriv.neg.cast h.slope.symm).cancel (h.norm.pow 2)
  have t := (v.rtwo.ge.mul h.coeff.ge).mul h.contact
  exact (q.sub (t.down (by decide))).cast (add_sub_cancel_right _ _)

lemma Cell.regular_end [CharZero F] (a : Cell v A .R) (b : Cell v B .V)
    (h : Step A B) : v.Ge (A.U-1) 1 := by
  have i := (b.linear_end.mul (a.slopeOrder.pow 3).ge).mul (a.norm.pow 2).ge
  exact (i.cast h.axis).left (a.axis (.inr rfl))

lemma Cell.regular_value [CharZero F] (a : Cell v A .R) (b : Cell v B .V)
    (h : Step A B) : v.R A.X 1 := by
  simpa only [Row.X,inv_one] using
    (((a.regular_end b h).stable (by decide) v.rone).inv one_ne_zero)

#print axioms Cell.high_contact
#print axioms Cell.high_deriv
#print axioms Cell.linear_end
#print axioms Cell.linear_low
#print axioms Cell.regular_end
#print axioms Cell.regular_value

end
end SigmaQuarticLocal

/- The sample selects the affine branch and rules out the alternative orientation. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}
variable {g f : Kind}

lemma Basic.delta (h : Basic A) :
    (A.T-A.Z*A.X)*A.U*A.T = A.sample*A.D^2-A.D := by
  have i : A.X*A.U=1 := inv_mul_cancel₀ h.mass
  linear_combination -h.sample-A.T*A.Z*i

lemma Cell.close (h : Cell v A .N) : v.Ge (A.T-A.Z*A.X) 2 := by
  have q := h.sampleInt.mul (h.norm.pow 2).ge
  have p := ((q.down (by decide : 2≤(0:ℤ)+Kind.N.d*2)).sub h.norm.ge).cast h.toBasic.delta.symm
  exact (p.cancel (h.distance (by decide))).cancel h.weight

lemma Step.orientation (h : Step A B) (e : Basic B) :
    A.m*A.Z*(1-A.X) = -2*B.w-B.Z*B.X := by
  rw [← e.first,mul_assoc,←h.first,←h.lead]
  have a := h.m
  have b := e.b
  field_simp

lemma Step.combine (h : Step A B) (e : Basic B) :
    A.m*A.Z*(A.X+1)-(2*B.T-B.Z*B.X)= -2*A.m*(A.T-A.Z*A.X) := by
  have i := h.orientation e
  have f := h.touch
  unfold Row.T at f ⊢
  linear_combination i+2*f

lemma Cell.direction (a : Cell v A .N) (e : Step A B) (b : Basic B) :
    v.Ge (A.m*A.Z*(A.X+1)-(2*B.T-B.Z*B.X)) 2 :=
  ((v.rtwo.ge.neg.mul a.slopeOrder.ge).mul a.close).cast (e.combine b).symm

lemma Cell.free_end [CharZero F] (a : Cell v A .N) (e : Step A B) (b : Cell v B .F) :
    v.Ge (A.X+1) 2 := by
  have t := (v.rtwo.ge.mul (b.distance (by decide)).ge).sub
    ((b.deriv.mul b.recip.ge).down (by decide))
  have f := (a.direction e b.toBasic).add t
  exact (f.cast (sub_add_cancel _ _)).left (a.slopeOrder.mul (a.axis (.inl rfl)))

#print axioms Basic.delta
#print axioms Cell.close
#print axioms Step.orientation
#print axioms Step.combine
#print axioms Cell.direction
#print axioms Cell.free_end

end
end SigmaQuarticLocal

/- Residue data used in both kinds of high-to-high transitions. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}
variable {g f : Kind}

lemma Cell.close_res (h : Cell v A .N) :
    v.R A.T (v.res A.Z*v.res A.X) :=
  h.close.stable (by decide) (h.deriv.red.mul h.recip.ge.red)

lemma Cell.relation (h : Cell v A g) (e : g=.N ∨ g=.R) :
    v.res A.w^2+v.res A.w+1=0 ∧ v.res A.w≠0 ∧
    v.res A.Z=v.res A.w*(1-v.res A.w) := by
  have w : v.Ge A.w 0 := h.contact.down (by rcases e with rfl|rfl <;> decide)
  have d := (d_res w.red).same (h.norm.zero_res (by rcases e with rfl|rfl <;> decide))
  refine ⟨d,?_,?_⟩
  · intro a
    rw [a] at d
    norm_num at d
  rw [(z_res w.red).eq]
  linear_combination d

lemma Cell.descend (a : Cell v A .N) (e : Step A B) (b : Cell v B g)
    (p : g=.N ∨ g=.R) (f : v.R B.T r) :
    v.res A.m*v.res A.Z*v.res A.X=v.res B.w+r ∧
    v.res A.m*v.res A.Z*(v.res A.X+1)=2*r-v.res B.Z*v.res B.X := by
  have i : v.Ge B.w 0 := b.contact.down (by rcases p with rfl|rfl <;> decide)
  have j : v.Ge B.Z 0 := b.deriv.down (by rcases p with rfl|rfl <;> decide)
  have k : v.Ge B.X 0 := b.recip.nonneg (by rcases p with rfl|rfl <;> decide)
  constructor
  · rw [mul_assoc]
    apply (a.slopeOrder.ge.red.mul a.close_res).unique (i.red.add f)
    rw [e.touch]
    unfold Row.T
    ring
  have u := (v.rtwo.mul f).sub (j.red.mul k.red)
  exact ((a.slopeOrder.ge.red.mul a.deriv.red).mul (a.recip.ge.red.add v.rone)).same
    ((a.direction e b.toBasic).stable (by decide) u)

#print axioms Cell.close_res
#print axioms Cell.relation
#print axioms Cell.descend

end
end SigmaQuarticLocal

/- The two residue equations are oriented by the sample. At a free drop the reciprocal reduces to minus one. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}
variable {g f : Kind}

lemma Cell.affine (a : Cell v A .N) (e : Step A B) (b : Cell v B .N) :
    ∃ y : F, y^2-3*y+3=0 ∧ v.res A.X= -1-y*v.res B.X := by
  obtain ⟨i,j⟩ := a.descend e b (.inl rfl) b.close_res
  obtain ⟨d,k,t⟩ := b.relation (.inl rfl)
  refine ⟨1-v.res B.w,by linear_combination d,?_⟩
  rw [t] at i j
  apply mul_left_cancel₀ k
  linear_combination v.res A.X*j-(v.res A.X+1)*i

lemma Cell.at_drop (a : Cell v A .N) (e : Step A B) (b : Cell v B .R) :
    ∃ y : F, y^2-3*y+3=0 ∧ v.res A.X*(1+y*v.res B.X)= -1 := by
  have c := (b.distance (by decide)).zero_res (by decide)
  obtain ⟨i,j⟩ := a.descend e b (.inr rfl) c
  obtain ⟨d,k,t⟩ := b.relation (.inr rfl)
  refine ⟨1-v.res B.w,by linear_combination d,?_⟩
  rw [t] at j
  apply mul_left_cancel₀ k
  linear_combination v.res A.X*j-(v.res A.X+1)*i

lemma Cell.at_free [CharZero F] (a : Cell v A .N) (e : Step A B) (b : Cell v B .F) :
    v.res A.X= -1 := by
  have g := (a.free_end e b).drop (by decide)
  exact eq_neg_of_add_eq_zero_left ((a.recip.ge.red.add v.rone).same g)

#print axioms Cell.affine
#print axioms Cell.at_drop
#print axioms Cell.at_free

end
end SigmaQuarticLocal

/- Exact identities for the two vertex values. These remove the linear coefficients before reduction. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}
variable {g f : Kind}

lemma Basic.vertex [CharZero K] (a : Basic A) :
    4*(A.vertex+1)*A.D^2 = 4*A.D-A.Z^2*A.X := by
  have h := a.slope
  have g := a.constant
  have i := a.b
  have j := a.d
  unfold Row.vertex Row.X Row.U
  field_simp
  linear_combination 4*A.b*A.D^2*g -
    (A.l*A.D^2-2*A.b*A.w*A.D^2-A.Z)*h

lemma Step.vertex [CharZero K] (h : Step A B) :
    4*A.m^2*B.vertex*A.D^2 = 3*A.U-4*A.D+(6-A.Z^2*A.X) := by
  have i := h.b
  have j := h.d
  have o := h.m
  have k : B.b=A.b/A.m^4 := (eq_div_iff (pow_ne_zero _ o)).mpr h.lead
  unfold Row.vertex
  rw [k]
  unfold Row.X
  have l := h.last
  have g := h.axis
  have p := A.identity
  unfold Row.U at *
  field_simp
  linear_combination 4*A.b*A.D^2*l -
    (B.l*A.m^3*A.D^2+A.Z*(A.b*A.D^2-1))*g -
    (A.b*A.D^2*(A.b*A.D^2-2))*p

lemma Step.offset (h : Step A B) : B.l*A.m^3-A.l = (4*A.w+1)*A.b := by
  apply mul_right_cancel₀ (pow_ne_zero 2 h.d)
  have w := h.axis
  have g := h.slope
  unfold Row.Z Row.U at w
  unfold Row.Z at g
  linear_combination w-g

#print axioms Basic.vertex
#print axioms Step.vertex
#print axioms Step.offset

end
end SigmaQuarticLocal

/- A spike must be followed by the free drop. A regular pole would produce a pole of the vertex value. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}
variable {g f : Kind}

lemma Cell.bounded_vertex [CharZero K] [CharZero F] (a : Cell v A .S) (e : Step A B) :
    v.Ge B.vertex 0 := by
  have f : v.Ge (3*A.U-4*A.D) (-4) :=
    (v.rthree.ge.mul a.weight.ge).sub (v.rfour.ge.mul a.norm.ge)
  have j : v.Ge (6-A.Z^2*A.X) 0 := by
    have l : v.Ge 6 0 := by simpa using (v.rnat 6).ge
    exact l.sub ((a.deriv.pow 2).mul a.recip.ge)
  have z := ((f.add (j.down (by decide))).cast e.vertex.symm).cancel (a.norm.pow 2)
  exact z.left (v.afour.mul (a.slopeOrder.pow 2))

lemma Cell.unbounded_vertex [CharZero K] [CharZero F] (a : Cell v A g)
    (p : g=.N ∨ g=.R) (b : v.Ge A.vertex 0) : False := by
  have d := a.norm.zero_res (by rcases p with rfl|rfl <;> decide)
  have z := a.axis p
  have x : v.At A.X 0 := by rcases p with rfl|rfl <;> exact a.recip
  have f := ((v.rfour.mul (b.red.add v.rone)).mul (d.pow 2)).unique
    ((v.rfour.mul d).sub ((z.ge.red.pow 2).mul x.ge.red)) a.toBasic.vertex
  have j := mul_ne_zero (pow_ne_zero 2 z.res) x.res
  exact j (by simpa using f.symm)

lemma Cell.spike [CharZero K] [CharZero F] (a : Cell v A .S) (e : Step A B)
    (b : Cell v B g) : g=.F := by
  have p : g=.N ∨ g=.R ∨ g=.F := by
    have l := a.next_kind e b
    cases g <;> revert l <;> decide
  rcases p with p|p|p
  · exact (b.unbounded_vertex (.inl p) (a.bounded_vertex e)).elim
  · exact (b.unbounded_vertex (.inr p) (a.bounded_vertex e)).elim
  exact p

#print axioms Cell.bounded_vertex
#print axioms Cell.unbounded_vertex
#print axioms Cell.spike

end
end SigmaQuarticLocal

/- At a spike, the product of the slope and contact reduces to the negative of the next contact. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}
variable {g f : Kind}

lemma Cell.spike_contact [CharZero F] (a : Cell v A .S) (h : Step A B)
    (b : Cell v B .F) : v.R (A.m*A.w) (-v.res B.w) := by
  have i : v.Ge (A.m*A.w) 0 := a.slopeOrder.ge.mul a.contact
  have j := ((v.rtwo.mul i.red).add (a.slopeOrder.zero_res (by decide))).cast
    (show 2*(A.m*A.w)+A.m=A.m*A.Z by unfold Row.Z;ring) rfl
  have t := (j.mul (v.rone.sub (a.recip.zero_res (by decide)))).unique
    ((v.rtwo.neg.mul b.contact.red).sub (b.deriv.red.mul (b.recip.zero_res (by decide))))
    (h.orientation b.toBasic)
  refine ⟨i,?_⟩
  linear_combination t/2

lemma Cell.spike_norm (a : Cell v A .S) : v.R (A.w^2/A.D) 1 := by
  have i : v.Ge (A.w^2-A.D) (-2) := (a.contact.neg.sub (v.rone.ge.down (by decide))).cast
    (show -A.w-1=A.w^2-A.D by unfold Row.D;ring)
  have g := i.div a.norm
  rw [sub_div,div_self a.d] at g
  exact g.stable (by decide) v.rone

lemma Cell.free_vertex [CharZero K] [CharZero F] (a : Cell v A .F) :
    v.R A.vertex ((v.res A.D)⁻¹-1) := by
  have i : v.At A.D 0 := a.norm
  have g := ((v.rfour.mul i.ge.red).sub
    ((a.deriv.red.pow 2).mul (a.recip.zero_res (by decide)))).cast a.toBasic.vertex.symm rfl
  have k := (g.div (i.ge.red.pow 2) (pow_ne_zero _ i.res)).div v.rfour (by norm_num)
  apply (k.sub v.rone).cast
  · have j := a.d
    field_simp
    ring
  have l := i.res
  field_simp
  ring

#print axioms Cell.spike_contact
#print axioms Cell.spike_norm
#print axioms Cell.free_vertex

end
end SigmaQuarticLocal

/- Comparison of adjacent vertices determines the leading residue of the product b times the square of the contact. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}
variable {g f : Kind}

lemma Step.compare [CharZero K] (h : Step A B) :
    4*(A.m*A.w)^2*B.vertex=3*(A.b*A.w^2)-4*(A.w^2/A.D)+
      (6-A.Z^2*A.X)*(A.w/A.D)^2 := by
  have i := h.vertex
  have g := h.d
  unfold Row.U at i
  field_simp
  linear_combination A.w^2*i

lemma Cell.leading (a : Cell v A .S) : v.Ge (A.b*A.w^2) 0 :=
  a.coeff.ge.mul (a.contact.pow 2)

lemma Cell.comparison [CharZero K] [CharZero F] (a : Cell v A .S) (h : Step A B)
    (b : Cell v B .F) :
    4*(v.res B.w)^2*((v.res B.D)⁻¹-1)=3*v.res (A.b*A.w^2)-4 := by
  have l : v.Ge 6 0 := by simpa using (v.rnat 6).ge
  have j : v.Ge (6-A.Z^2*A.X) 0 := l.sub ((a.deriv.pow 2).mul a.recip.ge)
  have i := (j.mul ((a.contact.div a.norm).pow 2)).drop (by decide)
  have r := (v.rfour.mul ((a.spike_contact h b).pow 2)).mul b.free_vertex
  have e := r.unique (((v.rthree.mul a.leading.red).sub (v.rfour.mul a.spike_norm)).add i)
    h.compare
  simpa only [neg_sq,mul_one,add_zero] using e

lemma Cell.spike_constant (a : Cell v A .S) :
    v.R A.k (v.res (A.b*A.w^2)-1) := by
  have f := ((a.contact.mul a.deriv).add a.norm.ge).cast a.constant.symm
  have t := f.cancel (a.norm.pow 2)
  have j := t.cast (show A.k+1-A.b*A.w^2=A.k-(A.b*A.w^2-1) by ring)
  exact j.stable (by decide) (a.leading.red.sub v.rone)

#print axioms Step.compare
#print axioms Cell.leading
#print axioms Cell.comparison
#print axioms Cell.spike_constant

end
end SigmaQuarticLocal

/- The ratio at a spike as a rational function of the leading residue. The unit hypothesis on the constant is supplied by the preceding row. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}
variable {g f : Kind}

lemma Cell.spike_linear (a : Cell v A .S) : v.Ge (A.l+2*A.b*A.w) 6 :=
  (a.deriv.neg.cast a.slope.symm).cancel (a.norm.pow 2)

lemma Cell.spike_quad (a : Cell v A .S) :
    v.R (A.l^2/A.b) (4*v.res (A.b*A.w^2)) := by
  have e := a.spike_linear
  have g : v.Ge (2*A.b*A.w) 2 := (v.rtwo.ge.mul a.coeff.ge).mul a.contact
  have i := (e.down (by decide : (2:ℤ)≤6)).sub g
  have j : v.Ge A.l 2 := i.cast (add_sub_cancel_right _ _)
  have d := (e.mul (j.sub g)).div a.coeff
  have t := d.cast (show (A.l+2*A.b*A.w)*(A.l-2*A.b*A.w)/A.b =
      A.l^2/A.b-4*(A.b*A.w^2) by
    have b := a.b
    field_simp
    ring)
  exact t.stable (by decide) (v.rfour.mul a.leading.red)

lemma Cell.spike_ratio (a : Cell v A .S) (c : v.At A.k 0) :
    v.R A.ratio (4*v.res (A.b*A.w^2)/(v.res (A.b*A.w^2)-1)) := by
  have h := a.spike_quad.div a.spike_constant (a.spike_constant.ne c)
  exact h.cast (by unfold Row.ratio;rw [div_div]) rfl

#print axioms Cell.spike_linear
#print axioms Cell.spike_quad
#print axioms Cell.spike_ratio

end
end SigmaQuarticLocal

/- The quartic polynomials of the chain model follow from the vertex comparison at a spike. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}
variable {g f : Kind}
open SigmaParula (num den)

lemma numerators (k : s≠0) (q : u^2+u+1=s)
    (h : 4*u^2*(s⁻¹-1)=3*r-4) :
    num (2*u+1)= -12*s*r ∧ den (2*u+1)= -12*s*(r-1) := by
  have i : 4*u^2*(1-s)=s*(3*r-4) := by
    rw [← h]
    field_simp
  unfold num den
  constructor
  · linear_combination -4*i+16*(u^2-1)*q
  linear_combination -4*i+(16*u^2-4)*q

theorem Cell.spike_polynomial [CharZero K] [CharZero F] (a : Cell v A .S)
    (h : Step A B) (b : Cell v B .F) (k : v.At A.k 0) :
    v.Ge A.ratio 0 ∧
      v.res A.ratio*den (v.res B.Z)=4*num (v.res B.Z) := by
  have d : v.At B.D 0 := b.norm
  have i := (d_res b.contact.red).eq
  have j := a.spike_ratio k
  obtain ⟨u,t⟩ := numerators d.res i.symm (a.comparison h b)
  refine ⟨j.ge,?_⟩
  rw [j.eq,(z_res b.contact.red).eq,t,u]
  have l := a.spike_constant.ne k
  field_simp

#print axioms numerators
#print axioms Cell.spike_polynomial

end
end SigmaQuarticLocal

/- Exact formulas for the ratio at the next row and its two useful normalizations. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}
variable {g f : Kind}

def Row.image (A : Row K) := (A.U-3)*A.D+3
def Row.scaled (A : Row K) := (1-3*A.X)*A.D+3*A.X

lemma Step.image_ne (h : Step A B) (e : A.image≠0) : B.k≠0 := by
  intro i
  have a := h.last
  rw [i,zero_mul,zero_mul] at a
  exact e a.symm

lemma Step.ratio (h : Step A B) :
    B.ratio=A.Z^2*(A.U-1)^2/(A.U*A.image) := by
  have d : A.image=B.k*A.m^2*A.D^2 := h.last.symm
  rw [←mul_pow,←h.axis,d]
  unfold Row.ratio Row.U
  rw [←h.lead]
  have i := h.d
  have j := h.m
  rw [show (B.l*A.m^3*A.D^2)^2=B.l^2*(A.m^6*A.D^4) by ring]
  rw [show B.b*A.m^4*A.D^2*(B.k*A.m^2*A.D^2)=B.b*B.k*(A.m^6*A.D^4) by ring]
  exact (mul_div_mul_right _ _ (mul_ne_zero (pow_ne_zero _ j) (pow_ne_zero _ i))).symm

lemma Basic.scaled (a : Basic A) : A.image*A.X=A.scaled := by
  have i : A.U*A.X=1 := mul_inv_cancel₀ a.mass
  unfold Row.image Row.scaled
  linear_combination A.D*i

lemma Step.scaled_ratio (h : Step A B) :
    B.ratio=A.Z^2*(1-A.X)^2/A.scaled := by
  have i : A.U*A.X=1 := mul_inv_cancel₀ h.toBasic.mass
  have j : A.X≠0 := inv_ne_zero h.toBasic.mass
  rw [h.ratio,←mul_div_mul_right _ _ (pow_ne_zero 2 j),← h.toBasic.scaled]
  rw [show A.Z^2*(A.U-1)^2*A.X^2=A.Z^2*(1-A.X)^2 by
        rw [mul_assoc,←mul_pow,sub_mul,i,one_mul],
      show A.U*A.image*A.X^2=A.image*A.X by linear_combination A.image*A.X*i]

#print axioms Step.image_ne
#print axioms Step.ratio
#print axioms Basic.scaled
#print axioms Step.scaled_ratio

end
end SigmaQuarticLocal

/- The ratio after the free drop is the square of the derivative divided by the norm. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}
variable {g f : Kind}

lemma Cell.free_scaled (a : Cell v A .F) : v.R A.scaled (v.res A.D) := by
  have x := a.recip.zero_res (by decide)
  exact (((v.rone.sub (v.rthree.mul x)).mul a.norm.ge.red).add (v.rthree.mul x)).cast
    rfl (by ring)

lemma Cell.free_next (a : Cell v A .F) (h : Step A B) : v.At B.k 0 := by
  have i := a.free_scaled.unit (show v.At A.D 0 from a.norm).res
  have j := (i.cast a.toBasic.scaled.symm).cancel a.recip
  exact ((j.cast h.last.symm).cancel (a.norm.pow 2)).cancel (a.slopeOrder.pow 2)

lemma Cell.free_ratio (a : Cell v A .F) (h : Step A B) :
    v.R B.ratio (v.res A.Z^2/v.res A.D) := by
  have d := (show v.At A.D 0 from a.norm).res
  have i := (a.deriv.red.pow 2).mul ((v.rone.sub (a.recip.zero_res (by decide))).pow 2)
  exact (i.div a.free_scaled d).cast h.scaled_ratio.symm (by ring)

lemma Cell.free_axis (a : Cell v A .F) (h : Step A B) :
    4*v.res A.Z^2 = v.res B.ratio*(v.res A.Z^2+3) := by
  rw [(a.free_ratio h).eq,SigmaQuarticLocal.relation a.deriv.red a.norm.ge.red]
  have d := (show v.At A.D 0 from a.norm).res
  field_simp

lemma Cell.free_zero [CharZero F] (a : Cell v A .F) (h : Step A B)
    (p : v.R B.ratio 0) : v.res A.Z=0 := by
  have i := a.free_axis h
  rw [p.eq] at i
  simpa using i

#print axioms Cell.free_scaled
#print axioms Cell.free_next
#print axioms Cell.free_ratio
#print axioms Cell.free_axis
#print axioms Cell.free_zero

end
end SigmaQuarticLocal

/- The reduced ratio after a regular drop is the input to the first quadratic equation. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}
variable {g f : Kind}

lemma Cell.regular_image (a : Cell v A .R) : v.R A.image 3 := by
  have d := a.norm.zero_res (by decide)
  exact (((a.weight.ge.red.sub v.rthree).mul d).add v.rthree).cast rfl (by ring)

lemma Cell.regular_next [CharZero F] (a : Cell v A .R) (h : Step A B) : v.At B.k 0 := by
  have i := a.regular_image.unit (by norm_num)
  exact ((i.cast h.last.symm).cancel (a.norm.pow 2)).cancel (a.slopeOrder.pow 2)

lemma Cell.regular_ratio [CharZero F] (a : Cell v A .R) (h : Step A B) :
    v.R B.ratio (-((v.res A.U-1)^2)/v.res A.U) := by
  have k := (show v.At A.U 0 from a.weight).res
  have t := a.weight.ge.red.mul a.regular_image
  have d := SigmaQuarticLocal.relation a.deriv.red (a.norm.zero_res (by decide))
  have l := (a.deriv.red.pow 2).mul ((a.weight.ge.red.sub v.rone).pow 2)
  refine (l.div t (mul_ne_zero k (by norm_num))).cast h.ratio.symm ?_
  rw [show v.res A.Z^2= -3 by linear_combination d]
  field_simp

theorem Cell.regular_eq [CharZero F] (a : Cell v A .R) (h : Step A B) :
    (v.res A.X-1)^2+v.res B.ratio*v.res A.X=0 := by
  have k := (show v.At A.U 0 from a.weight).res
  have u : v.res A.X=(v.res A.U)⁻¹ := (a.weight.ge.red.inv k).eq
  rw [u,(a.regular_ratio h).eq]
  field_simp
  ring

#print axioms Cell.regular_image
#print axioms Cell.regular_next
#print axioms Cell.regular_ratio
#print axioms Cell.regular_eq

end
end SigmaQuarticLocal

/- At a stationary low row the two constants have residues one third and four thirds after scaling. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}
variable {g f : Kind}

lemma Cell.low_norm [CharZero F] (a : Cell v A .L) : v.R A.D (3/4) := by
  have i := SigmaQuarticLocal.relation (a.deriv.drop (by decide)) a.norm.ge.red
  refine ⟨a.norm.ge,?_⟩
  linear_combination -i/4

lemma Cell.low_constant [CharZero F] (a : Cell v A .L) : v.R A.k (1/3) := by
  have d := a.low_norm
  have f := (a.contact.red.mul (a.deriv.drop (by decide))).add d
  have t := (f.cast a.constant.symm rfl).div (d.pow 2) (by norm_num)
  have u := ((a.coeff.zero_res (by decide)).mul (a.contact.red.pow 2))
  refine ((t.add u).sub v.rone).cast ?_ (by ring)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 a.d)]
  ring

lemma Cell.low_scaled [CharZero F] (a : Cell v A .L) (h : Step A B) :
    v.R (B.k*A.m^2) (4/3) := by
  have d := a.low_norm
  have g := (((a.weight.zero_res (by decide)).sub v.rthree).mul d).add v.rthree
  have k := (g.cast h.last.symm rfl).div (d.pow 2) (by norm_num)
  exact k.cast (mul_div_cancel_right₀ _ (pow_ne_zero 2 a.d)) (by norm_num)

theorem Cell.low_next [CharZero F] (a : Cell v A .L) (h : Step A B) :
    v.At B.k 0 := ((a.low_scaled h).unit (by norm_num)).cancel (a.slopeOrder.pow 2)

#print axioms Cell.low_norm
#print axioms Cell.low_constant
#print axioms Cell.low_scaled
#print axioms Cell.low_next

end
end SigmaQuarticLocal

/- The ratio is divided by four at each stationary low step. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}
variable {g f : Kind}

lemma Cell.low_change (a : Cell v A .L) (h : Step A B) :
    v.Ge (B.l*A.m^3-A.l) 4 :=
  (((v.rfour.ge.mul a.contact).add v.rone.ge).mul a.coeff.ge).cast h.offset.symm

lemma Cell.low_quad (a : Cell v A .L) (h : Step A B) :
    v.Ge (A.l^2/A.b) 0 ∧ v.Ge ((B.l*A.m^3)^2/A.b-A.l^2/A.b) 2 := by
  have e := a.low_change h
  have b := a.linear_low
  have i : v.Ge (B.l*A.m^3) 2 := ((e.down (by decide : (2:ℤ)≤4)).add b).cast (sub_add_cancel _ _)
  exact ⟨(b.pow 2).div a.coeff,((e.mul (i.add b)).div a.coeff).cast (by ring)⟩

lemma Step.next_ratio (h : Step A B) :
    (B.l*A.m^3)^2/A.b/(B.k*A.m^2)=B.ratio := by
  rw [div_div,←h.lead]
  unfold Row.ratio
  rw [show (B.l*A.m^3)^2=B.l^2*A.m^6 by ring,
      show B.b*A.m^4*(B.k*A.m^2)=B.b*B.k*A.m^6 by ring]
  exact mul_div_mul_right _ _ (pow_ne_zero _ h.m)

theorem Cell.quarter [CharZero F] (a : Cell v A .L) (h : Step A B) :
    v.Ge A.ratio 0 ∧ v.Ge B.ratio 0 ∧ v.res A.ratio=4*v.res B.ratio := by
  obtain ⟨i,j⟩ := a.low_quad h
  have f : v.R A.ratio (v.res (A.l^2/A.b)/(1/3)) :=
    (i.red.div a.low_constant (by norm_num)).cast (by rw [div_div];rfl) rfl
  have g := (((j.stable (by decide) i.red).div (a.low_scaled h) (by norm_num))).cast
    h.next_ratio rfl
  refine ⟨f.ge,g.ge,?_⟩
  rw [f.eq,g.eq]
  ring

#print axioms Cell.low_change
#print axioms Cell.low_quad
#print axioms Step.next_ratio
#print axioms Cell.quarter

end
end SigmaQuarticLocal

/- Allowed transitions, the unit property at every spike with a predecessor, and the vanishing terminal ratio. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}
variable {g f : Kind}

lemma Cell.end_ratio (a : Cell v A .V) (k : v.At A.k 0) : v.R A.ratio 0 :=
  ((a.linear_end.pow 2).div (a.coeff.mul k)).drop (by decide)

def Kind.allows (g f : Kind) : Prop :=
  match g with
  | .N => f=.N ∨ f=.R ∨ f=.F
  | .R | .F | .L => f=.L ∨ f=.S ∨ f=.V
  | .S => f=.F
  | .V | .T => f=.T

lemma allowed_aux (p : g.out=f.b) (q : g=.S → f=.F) : g.allows f := by
  cases g <;> cases f <;> revert q p <;> simp [Kind.out,Kind.b,Kind.m,Kind.allows]

theorem Cell.allowed [CharZero K] [CharZero F] (a : Cell v A g) (h : Step A B)
    (b : Cell v B f) : g.allows f := by
  refine allowed_aux (a.next_kind h b) ?_
  rintro rfl
  exact a.spike h b

lemma Kind.to_low (p : g.out=4) : g=.R ∨ g=.L ∨ g=.F := by
  cases g <;> revert p <;> decide

theorem Cell.next_unit [CharZero F] (a : Cell v A g) (h : Step A B)
    (b : Cell v B f) (p : f.b=4) : v.At B.k 0 := by
  rcases Kind.to_low ((a.next_kind h b).trans p) with rfl|rfl|rfl
  · exact a.regular_next h
  · exact a.low_next h
  exact a.free_next h

#print axioms Cell.end_ratio
#print axioms allowed_aux
#print axioms Cell.allowed
#print axioms Kind.to_low
#print axioms Cell.next_unit

end
end SigmaQuarticLocal

/- The residue relations as an abstract finite word. The spike and terminal conditions require a unit constant on the low side. -/

namespace SigmaQuarticLocal
noncomputable section
open SigmaParula (Branch Run Exit Chain High Low Regular Window Timed num den)
variable {F : Type*} [Field F] [CharZero F]

structure Node (F : Type*) where
  kind : Kind
  x : F
  z : F
  r : F

def Node.J (P : Node F) := 4*P.z^2/(P.z^2+3)

def Node.obs (P : Node F) : F :=
  match P.kind with
  | .N | .R => P.x
  | .F => P.J
  | .L | .S => P.r
  | .V | .T => 0

structure Edge (P Q : Node F) : Prop where
  allowed : P.kind.allows Q.kind
  aff : P.kind=.N → Q.kind=.N → ∃ a : F, Branch a ∧ P.x= -1-a*Q.x
  regular : P.kind=.N → Q.kind=.R → ∃ a : F, Branch a ∧ P.x*(1+a*Q.x)= -1
  free : P.kind=.N → Q.kind=.F → P.x= -1
  entry : P.kind=.R → (P.x-1)^2+Q.r*P.x=0
  out : P.kind=.F → 4*P.z^2=Q.r*(P.z^2+3)
  divide : P.kind=.L → P.r=4*Q.r
  spike : P.kind=.S → P.r*den Q.z=4*num Q.z
  vanish : P.kind=.V → P.r=0

variable {K Γ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {A B : Row K} {g f : Kind}

def reduce (v : Scale K F Γ) (A : Row K) (g : Kind) : Node F :=
  ⟨g,v.res A.X,v.res A.Z,v.res A.ratio⟩

theorem Cell.edge (a : Cell v A g) (h : Step A B) (b : Cell v B f)
    (k : g.b=4 → v.At A.k 0) : Edge (reduce v A g) (reduce v B f) := by
  refine ⟨a.allowed h b,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change g=.N → f=.N → _
    rintro rfl rfl
    exact a.affine h b
  · change g=.N → f=.R → _
    rintro rfl rfl
    exact a.at_drop h b
  · change g=.N → f=.F → _
    rintro rfl rfl
    exact a.at_free h b
  · change g=.R → _
    rintro rfl
    exact a.regular_eq h
  · change g=.F → _
    rintro rfl
    exact a.free_axis h
  · change g=.L → _
    rintro rfl
    exact (a.quarter h).2.2
  · change g=.S → _
    rintro rfl
    have e := a.spike h b
    subst f
    exact (a.spike_polynomial h b (k rfl)).2
  change g=.V → _
  rintro rfl
  exact (a.end_ratio (k rfl)).eq

#print axioms Cell.edge

end
end SigmaQuarticLocal

/- Adding neutral steps, regular entries, and spike pairs to the timed model. -/

namespace SigmaQuarticLocal
noncomputable section
open SigmaParula (Branch Run Exit Chain High Low Regular Window Timed num den)
variable {F : Type*} [Field F] [CharZero F]
variable {P Q : Node F} {x y z r s : F} {j k i m n t d : ℕ}

omit [CharZero F] in
lemma initial (h : Timed n r d) : Low r d := by
  exact ⟨(r,d),⟨n,h⟩,0,by simp,by simp⟩

omit [CharZero F] in
lemma delay (h : Low r d) (p : s=4*r) : Low s (d+1) := by
  obtain ⟨a,q,t,e,i⟩ := h
  exact ⟨a,q,t+1,by rw [p,e,pow_succ',mul_assoc],by omega⟩

omit [CharZero F] in
lemma enter (h : Low r d) (p : (s-1)^2+r*s=0) : Regular s (d+1) := by
  obtain ⟨a,q,t,e,i⟩ := h
  exact ⟨a,q,t,by rw [←e];exact p,by omega⟩

omit [CharZero F] in
lemma lift_spike (g : Low r d) (a : 4*z^2=r*(z^2+3))
    (b : s*den z=4*num z) : Low s (d+2) := by
  obtain ⟨p,⟨n,q⟩,t,e,i⟩ := g
  rw [i]
  exact initial (Timed.step q t z (by rw [←e];exact a) b)

lemma last_spike (a : 4*z^2=(0:F)*(z^2+3)) (b : s*den z=4*num z) :
    Low s 0 := by
  have t : z=0 := by simpa using a
  rw [t] at b
  unfold num den at b
  rw [show s=13 by linear_combination -b/4]
  exact initial Timed.last

lemma Edge.readout (e : Edge P Q) (p : P.kind=.F) : P.J=Q.r := by
  have h := e.out p
  have g : P.z^2+3≠0 := by
    intro d
    rw [d] at h
    have i : (12:F)=0 := by linear_combination 4*d-h
    norm_num at i
  exact (div_eq_iff g).mpr h

omit [CharZero F] in
lemma add_run (p : High x n) (a : Branch z) (i : y= -1-z*x) : High y (n+1) := by
  obtain ⟨s,k,l,g,⟨b,u,q,e,w⟩,rfl⟩ := p
  rw [i]
  exact ⟨s,k,l+1,g,⟨b,u,q,e,.cons z a w⟩,by omega⟩

#print axioms initial
#print axioms delay
#print axioms enter
#print axioms lift_spike
#print axioms last_spike
#print axioms Edge.readout
#print axioms add_run

end
end SigmaQuarticLocal

/- A finite trace with an inactive final position. Cover bounds the index of every later spike. -/

namespace SigmaQuarticLocal
noncomputable section
open SigmaParula (Branch Run Exit Chain High Low Regular Window Timed num den)
variable {F : Type*} [Field F] [CharZero F]
variable {P Q : Node F} {x y z r s : F} {j k i m n t d : ℕ}
variable {W : ℕ → Node F}

structure Ends (W : ℕ → Node F) (k : ℕ) : Prop where
  edge : ∀ i, i< k → Edge (W i) (W (i+1))
  last : (W k).kind=.T

def Quiet (W : ℕ → Node F) (k i : ℕ) :=
  ∀ j, i≤ j → j≤ k → (W j).kind≠.S

def Cover (W : ℕ → Node F) (k i d : ℕ) :=
  ∀ j, i≤ j → j≤ k → (W j).kind=.S → j≤ i+d

def Future (W : ℕ → Node F) (k i : ℕ) :=
  ((W i).r=0 ∧ Quiet W k i) ∨ ∃ d, Low (W i).r d ∧ Cover W k i d

omit [Field F] [CharZero F] in
lemma Quiet.back (q : Quiet W k (i+1)) (a : (W i).kind≠.S) : Quiet W k i := by
  intro j h l
  rcases Nat.eq_or_lt_of_le h with rfl|p
  · exact a
  exact q j p l

omit [Field F] [CharZero F] in
lemma Cover.back (c : Cover W k (i+1) d) : Cover W k i (d+1) := by
  intro j h l p
  rcases Nat.eq_or_lt_of_le h with rfl|r
  · omega
  have := c j r l p
  omega

omit [CharZero F] in
lemma Ends.lt (h : Ends W k) (p : i≤ k) (e : (W i).kind≠.T) : i< k :=
  lt_of_le_of_ne p (fun g => e (g.symm ▸ h.last))

omit [CharZero F] in
lemma Ends.inactive (h : Ends W k) (p : (W i).kind=.T) (l : i≤ j) (w : j≤ k) :
    (W j).kind=.T := by
  induction l with
  | refl => exact p
  | @step j l ih =>
    have b := (h.edge j w).allowed
    rw [ih (by omega)] at b
    exact b

omit [CharZero F] in
lemma Ends.terminal (h : Ends W k) (p : i≤ k) (a : (W i).kind=.V) :
    Future W k i := by
  have l := h.lt p (by rw [a];decide)
  have e := h.edge i l
  have b := e.allowed
  rw [a] at b
  refine .inl ⟨e.vanish a,Quiet.back ?_ (by rw [a];decide)⟩
  intro j d w
  rw [h.inactive b d w]
  decide

#print axioms Quiet.back
#print axioms Cover.back
#print axioms Ends.lt
#print axioms Ends.inactive
#print axioms Ends.terminal

end
end SigmaQuarticLocal

/- Every position on the low side either has zero ratio and a quiet future or has a timed chain covering all later spikes. -/

namespace SigmaQuarticLocal
noncomputable section
open SigmaParula (Branch Run Exit Chain High Low Regular Window Timed num den)
variable {F : Type*} [Field F] [CharZero F]
variable {P Q : Node F} {x y z r s : F} {j k i m n t d : ℕ}
variable {W : ℕ → Node F}

omit [CharZero F] in
lemma Edge.low (e : Edge P Q) (h : P.kind=.L ∨ P.kind=.R ∨ P.kind=.F) :
    Q.kind.b=4 := by
  have p := e.allowed
  rcases h with a|a|a <;> rw [a] at p <;> change Q.kind=.L ∨ Q.kind=.S ∨ Q.kind=.V at p <;>
    rcases p with p|p|p <;> rw [p] <;> rfl

omit [CharZero F] in
lemma Future.prev (e : Edge (W i) (W (i+1))) (p : (W i).kind=.L)
    (h : Future W k (i+1)) : Future W k i := by
  rcases h with ⟨f,q⟩|⟨d,l,u⟩
  · exact .inl ⟨by rw [e.divide p,f,mul_zero],q.back (by rw [p];decide)⟩
  exact .inr ⟨d+1,delay l (e.divide p),u.back⟩

lemma Future.pair (e : Edge (W i) (W (i+1))) (f : Edge (W (i+1)) (W (i+2)))
    (p : (W i).kind=.S) (h : Future W k (i+2)) : Future W k i := by
  have j := e.allowed
  rw [p] at j
  have t := f.out j
  rcases h with ⟨g,q⟩|⟨d,l,u⟩
  · rw [g] at t
    refine .inr ⟨0,last_spike t (e.spike p),?_⟩
    have v := q.back (show (W (i+1)).kind≠.S by
      change (W (i+1)).kind=.F at j
      rw [j];decide)
    intro m a b c
    exact le_of_not_gt (fun o => v m o b c)
  exact .inr ⟨d+2,lift_spike l t (e.spike p),u.back.back⟩

theorem Ends.future (h : Ends W k) {i : ℕ} (p : i≤ k) (a : (W i).kind.b=4) :
    Future W k i := by
  have l := h.lt p (by intro t;rw [t] at a;exact (by decide : Kind.T.b≠4) a)
  have e := h.edge i l
  have w : (W i).kind=.L ∨ (W i).kind=.S ∨ (W i).kind=.V := by
    revert a
    cases (W i).kind <;> decide
  rcases w with w|w|w
  · exact Future.prev e w (h.future (i:=i+1) l (e.low (.inl w)))
  · have f := e.allowed
    rw [w] at f
    change (W (i+1)).kind=.F at f
    have j := h.lt l (by rw [f];decide)
    have g := h.edge (i+1) j
    exact Future.pair e g w (h.future (i:=i+2) j (g.low (.inr (.inr f))))
  exact h.terminal p w
termination_by k-i
decreasing_by all_goals omega

#print axioms Edge.low
#print axioms Future.prev
#print axioms Future.pair
#print axioms Ends.future

end
end SigmaQuarticLocal

/- Every stationary high position or regular drop in an ending word has algebraic reciprocal. -/

namespace SigmaQuarticLocal
noncomputable section
open SigmaParula (Branch Run Exit Chain High Low Regular Window Timed num den)
variable {F : Type*} [Field F] [CharZero F]
variable {P Q : Node F} {x y z r s : F} {j k i m n t d : ℕ}
variable {W : ℕ → Node F}

theorem Ends.regular (h : Ends W k) (p : i≤ k) (e : (W i).kind=.R) :
    ((W i).x=1 ∧ Quiet W k i) ∨
      ∃ d, Regular (W i).x d ∧ Cover W k i d := by
  have l := h.lt p (by rw [e];decide)
  have g := h.edge i l
  have q := g.entry e
  rcases h.future l (g.low (.inr (.inl e))) with ⟨b,c⟩|⟨d,f,c⟩
  · rw [b] at q
    exact .inl ⟨by simpa [sub_eq_zero] using q,c.back (by rw [e];decide)⟩
  exact .inr ⟨d+1,enter f q,c.back⟩

theorem Ends.reg_alg (h : Ends W k) (p : i≤ k) (e : (W i).kind=.R) :
    (W i).x∈algebraicClosure ℚ F := by
  rcases h.regular p e with ⟨q,_⟩|⟨_,g,_⟩
  · rw [q]
    exact one_mem _
  exact g.alg

omit [CharZero F] in
lemma Edge.next_high (e : Edge P Q) (p : P.kind=.N) :
    Q.kind=.N ∨ Q.kind=.R ∨ Q.kind=.F := by
  have g := e.allowed
  rw [p] at g
  exact g

theorem Ends.high_alg (h : Ends W k) {i : ℕ} (p : i≤ k) (e : (W i).kind=.N) :
    (W i).x∈algebraicClosure ℚ F := by
  have l := h.lt p (by rw [e];decide)
  have g := h.edge i l
  rcases g.next_high e with a|a|a
  · obtain ⟨b,q,t⟩ := g.aff e a
    rw [t]
    have c := SigmaParula.root_alg q.root (q.mem q.root)
    exact sub_mem (neg_mem (one_mem _)) (mul_mem c (h.high_alg (i:=i+1) l a))
  · obtain ⟨b,q,t⟩ := g.regular e a
    have c : Exit (W (i+1)).x (W i).x 0 := ⟨b,(W i).x,q,t,.nil⟩
    exact c.alg (h.reg_alg l a)
  rw [g.free e a]
  exact neg_mem (one_mem _)
termination_by k-i
decreasing_by omega

theorem Ends.alg (h : Ends W k) (p : i≤ k) (e : (W i).kind=.N ∨ (W i).kind=.R) :
    IsAlgebraic ℚ (W i).x :=
  mem_algebraicClosure_iff.mp (e.elim (h.high_alg p) (h.reg_alg p))

#print axioms Ends.regular
#print axioms Ends.reg_alg
#print axioms Edge.next_high
#print axioms Ends.high_alg
#print axioms Ends.alg

end
end SigmaQuarticLocal

/- A direct transition from a stationary pole to a free drop can be read back to any earlier position. -/

namespace SigmaQuarticLocal
noncomputable section
open SigmaParula (Branch Run Exit Chain High Low Regular Window Timed num den)
variable {F : Type*} [Field F] [CharZero F]
variable {P Q : Node F} {x y z r s : F} {j k i m n t d : ℕ}
variable {W : ℕ → Node F}

def Jump (W : ℕ → Node F) (i : ℕ) := (W i).kind=.N ∧ (W (i+1)).kind=.F

omit [CharZero F] in
lemma Edge.before (e : Edge P Q) (p : Q.kind=.N) : P.kind=.N := by
  have g := e.allowed
  rw [p] at g
  revert g
  cases P.kind <;> simp [Kind.allows]

omit [CharZero F] in
lemma Edge.before_free (e : Edge P Q) (p : Q.kind=.F) : P.kind=.N ∨ P.kind=.S := by
  have g := e.allowed
  rw [p] at g
  revert g
  cases P.kind <;> simp [Kind.allows]

omit [CharZero F] in
theorem Ends.jump (h : Ends W k) (j₀ : j< k) (t : Jump W j) (p : i≤ j) :
    (W i).kind=.N ∧ Run (-1) (j-i) (W i).x := by
  induction p using Nat.decreasingInduction with
  | self =>
    rw [Nat.sub_self,(h.edge j j₀).free t.1 t.2]
    exact ⟨t.1,.nil⟩
  | of_succ i a ih =>
    have e := h.edge i (by omega)
    have c := e.before ih.1
    obtain ⟨y,v,w⟩ := e.aff c ih.1
    rw [w,show j-i=j-(i+1)+1 by omega]
    exact ⟨c,.cons y v ih.2⟩

omit [CharZero F] in
lemma Ends.jump_window (h : Ends W k) (j₀ : j< k) (t : Jump W j) (p : i≤ j) :
    Window (W i).obs (j-i) := by
  obtain ⟨g,c⟩ := h.jump j₀ t p
  rw [Node.obs,g]
  exact .inr (.inr (.inr c))

#print axioms Edge.before
#print axioms Edge.before_free
#print axioms Ends.jump
#print axioms Ends.jump_window

end
end SigmaQuarticLocal

/- In the absence of a direct jump every later spike is covered by a timed prefix. -/

namespace SigmaQuarticLocal
noncomputable section
open SigmaParula (Branch Run Exit Chain High Low Regular Window Timed num den)
variable {F : Type*} [Field F] [CharZero F]
variable {P Q : Node F} {x y z r s : F} {j k i m n t d : ℕ}
variable {W : ℕ → Node F}

def NoJump (W : ℕ → Node F) (k i : ℕ) :=
  ∀ m, i≤ m → m< k → ¬Jump W m

theorem Ends.high_spike (h : Ends W k) (p : j≤ k) (s : (W j).kind=.S)
    {i : ℕ} (l : i≤ j) (e : (W i).kind=.N) (w : NoJump W k i) :
    ∃ n, High (W i).x n ∧ j≤ i+n := by
  have a : i< j := lt_of_le_of_ne l (by rintro rfl;rw [e] at s;contradiction)
  have g := h.edge i (by omega)
  rcases g.next_high e with b|b|b
  · have o : NoJump W k (i+1) := fun m f u => w m (by omega) u
    obtain ⟨n,q,c⟩ := h.high_spike p s (i:=i+1) a b o
    obtain ⟨y,v,t⟩ := g.aff e b
    exact ⟨n+1,add_run q v t,by omega⟩
  · rcases h.regular (i:=i+1) (by omega) b with ⟨_,q⟩|⟨d,q,u⟩
    · exact (q j a p s).elim
    obtain ⟨y,v,t⟩ := g.regular e b
    have c := u j a p s
    exact ⟨d+1,⟨_,d,0,q,⟨y,(W i).x,v,t,.nil⟩,rfl⟩,by omega⟩
  exact (w i le_rfl (by omega) ⟨e,b⟩).elim
termination_by j-i
decreasing_by omega

theorem Ends.spike_window (h : Ends W k) (p : j≤ k) (s : (W j).kind=.S)
    (l : i≤ j) (w : NoJump W k i) :
    ∃ n, Window (W i).obs n ∧ j≤ i+n+1 := by
  have a : i≤ k := l.trans p
  rcases show (W i).kind=.N ∨ (W i).kind=.R ∨ (W i).kind=.F ∨
      (W i).kind.b=4 ∨ (W i).kind=.T by cases (W i).kind <;> decide with e|e|e|e|e
  · obtain ⟨n,v,t⟩ := h.high_spike p s l e w
    exact ⟨n,by rw [Node.obs,e];exact .inl v,by omega⟩
  · rcases h.regular a e with ⟨_,q⟩|⟨n,v,t⟩
    · exact (q j l p s).elim
    have := t j l p s
    exact ⟨n,by rw [Node.obs,e];exact .inr (.inl v),by omega⟩
  · have b : i< j := lt_of_le_of_ne l (by rintro rfl;rw [e] at s;contradiction)
    have g := h.edge i (by omega)
    rcases h.future (i:=i+1) (by omega) (g.low (.inr (.inr e))) with ⟨_,q⟩|⟨n,v,t⟩
    · exact (q j b p s).elim
    have := t j b p s
    refine ⟨n,?_,by omega⟩
    have j₀ : (W i).obs=(W (i+1)).r := by
      rw [Node.obs,e]
      exact g.readout e
    rw [j₀]
    exact .inr (.inr (.inl v))
  · rcases h.future a e with ⟨_,q⟩|⟨n,v,t⟩
    · exact (q j l p s).elim
    have := t j l p s
    have j₀ : (W i).obs=(W i).r := by
      have f : (W i).kind=.L ∨ (W i).kind=.S ∨ (W i).kind=.V := by
        revert e
        cases (W i).kind <;> decide
      rcases f with f|f|f
      · rw [Node.obs,f]
      · rw [Node.obs,f]
      have z := (h.edge i (h.lt a (by rw [f];decide))).vanish f
      rw [Node.obs,f,z]
    rw [j₀]
    exact ⟨n,.inr (.inr (.inl v)),by omega⟩
  have g := h.inactive e l p
  rw [g] at s
  contradiction

#print axioms Ends.high_spike
#print axioms Ends.spike_window

end
end SigmaQuarticLocal

/- Two separated observations with bounded windows exclude every sufficiently late spike and free drop. -/

namespace SigmaQuarticLocal
noncomputable section
open SigmaParula (Branch Run Exit Chain High Low Regular Window Timed num den)
variable {F : Type*} [Field F] [CharZero F]
variable {P Q : Node F} {x y z r s : F} {j k i m n t d : ℕ}
variable {W : ℕ → Node F}

def Observed (W : ℕ → Node F) (i m : ℕ) := ∀ n, Window (W i).obs n → n≤ m

omit [CharZero F] in
lemma Ends.no_jump (h : Ends W k) (b : Observed W i m) (p : i+m< j) : NoJump W k j := by
  intro t a e f
  have g := b _ (h.jump_window e f (show i≤ t by omega))
  omega

lemma Ends.quiet (h : Ends W k) (b : Observed W i m) (p : i+m< j)
    (c : Observed W j n) : Quiet W k (j+n+2) := by
  intro t a e f
  obtain ⟨d,q,g⟩ := h.spike_window e f (show j≤ t by omega) (h.no_jump b p)
  have := c d q
  omega

theorem Ends.late (h : Ends W k) (b : Observed W i m) (p : i+m< j)
    (c : Observed W j n) (a : j+n+3≤ t) (e : t≤ k) :
    0≤(W t).kind.mass := by
  have q := h.quiet b p c
  by_contra! r
  have l : (W t).kind=.S ∨ (W t).kind=.F := by
    revert r
    cases (W t).kind <;> decide
  rcases l with u|u
  · exact q t (by omega) e u
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
  rcases (h.edge l e).before_free u with v|v
  · exact h.no_jump b p l (by omega) e ⟨v,u⟩
  exact q l (by omega) (by omega) v

def Universal (P : Polynomial ℚ) (m : ℕ) (F : Type*) [Field F] [CharZero F] :=
  ∀ x : F, ∀ n, Polynomial.aeval x P=0 → Window x n → n≤ m

lemma observed_of_root {P : Polynomial ℚ} (b : Universal P m F)
    (p : Polynomial.aeval (W i).obs P=0) : Observed W i m := fun n => b _ n p

#print axioms Ends.no_jump
#print axioms Ends.quiet
#print axioms Ends.late
#print axioms observed_of_root

end
end SigmaQuarticLocal

/- Transfer the residue trajectory of consecutive contacts, keeping a predecessor at the left boundary. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ] [CharZero K] [CharZero F]
variable {v : Scale K F Γ} {Y : ℕ → Row K} {G : ℕ → Kind} {k i j m n t : ℕ}

structure Trace (v : Scale K F Γ) (Y : ℕ → Row K) (G : ℕ → Kind) (k : ℕ) : Prop where
  cell : ∀ i, i≤ k → Cell v (Y i) (G i)
  step : ∀ i, i< k → Step (Y i) (Y (i+1))

omit [CharZero K] in
theorem classify (h : ∀ i, i≤ k → Ready v (Y i) (Y (i+1))) :
    ∃ G, Trace v Y G k := by
  classical
  have a : ∀ i, ∃ g, i≤ k → Cell v (Y i) g := by
    intro i
    by_cases p : i≤ k
    · obtain ⟨g,c⟩ := (h i p).classify
      exact ⟨g,fun _ => c⟩
    exact ⟨.T,fun u => (p u).elim⟩
  choose G b using a
  exact ⟨G,b,fun i p => (h i p.le).toStep⟩

def rows (v : Scale K F Γ) (Y : ℕ → Row K) (G : ℕ → Kind) (i : ℕ) :=
  reduce v (Y (i+1)) (G (i+1))

omit [CharZero K] in
lemma Trace.constant (h : Trace v Y G k) (i : ℕ) (p : i+1≤ k) (q : (G (i+1)).b=4) :
    v.At (Y (i+1)).k 0 :=
  (h.cell i (by omega)).next_unit (h.step i p) (h.cell (i+1) p) q

lemma Trace.edge (h : Trace v Y G (k+1)) (i : ℕ) (p : i< k) :
    Edge (rows v Y G i) (rows v Y G (i+1)) :=
  (h.cell (i+1) (by omega)).edge (h.step (i+1) (by omega))
    (h.cell (i+2) (by omega)) (h.constant i (by omega))

theorem Trace.ends (h : Trace v Y G (k+1)) (p : v.At (Y (k+1)).b 0) :
    Ends (rows v Y G) k := by
  refine ⟨h.edge,?_⟩
  have e := (h.cell (k+1) le_rfl).coeff.unique p
  change G (k+1)=.T
  revert e
  cases G (k+1) <;> decide

theorem Trace.alg (h : Trace v Y G (k+1)) (p : v.At (Y (k+1)).b 0)
    (a : i≤ k) (q : G (i+1)=.N ∨ G (i+1)=.R) : IsAlgebraic ℚ (v.res (Y (i+1)).X) :=
  (h.ends p).alg a q

#print axioms classify
#print axioms Trace.constant
#print axioms Trace.edge
#print axioms Trace.ends
#print axioms Trace.alg

end
end SigmaQuarticLocal

/- Observations are reductions of rational functions of the leading coefficient and the contact, taken only when integral. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ] [CharZero K] [CharZero F]
variable {v : Scale K F Γ} {Y : ℕ → Row K} {G : ℕ → Kind} {k i j m n t : ℕ}

def Row.output (A : Row K) := A.Z^2/A.D

def Row.read (A : Row K) (g : Kind) :=
  match g with
  | .N | .R => A.X
  | .F => A.output
  | .L | .S => A.ratio
  | .V | .T => 0

omit [CharZero K] in
lemma Cell.observation {A B : Row K} {g : Kind} (a : Cell v A g) (h : Step A B)
    (e : g.b=4 → v.At A.k 0) : v.R (A.read g) (reduce v A g).obs := by
  cases g with
  | N | R => exact a.recip.ge.red
  | V | T => exact v.rzero
  | L => exact (a.quarter h).1.red
  | S => exact (a.spike_ratio (e rfl)).ge.red
  | F =>
    have d := (show v.At A.D 0 from a.norm).res
    refine ((a.deriv.red.pow 2).div a.norm.ge.red d).cast rfl ?_
    change v.res A.Z^2/v.res A.D=4*v.res A.Z^2/(v.res A.Z^2+3)
    rw [SigmaQuarticLocal.relation a.deriv.red a.norm.ge.red]
    field_simp

omit [CharZero K] in
theorem Trace.observation (h : Trace v Y G (k+1)) (p : i< k) :
    v.R ((Y (i+1)).read (G (i+1))) (rows v Y G i).obs :=
  (h.cell (i+1) (by omega)).observation (h.step (i+1) (by omega)) (h.constant i (by omega))

theorem Trace.late (h : Trace v Y G (k+1)) (p : v.At (Y (k+1)).b 0)
    (d : Observed (rows v Y G) i m) (u : i+m< j) (c : Observed (rows v Y G) j n)
    (a : j+n+3≤ t) (b : t≤ k) : v.Ge (Y (t+1)).U 0 :=
  (h.cell (t+1) (by omega)).weight.nonneg ((h.ends p).late d u c a b)

#print axioms Cell.observation
#print axioms Trace.observation
#print axioms Trace.late

end
end SigmaQuarticLocal

/- Three elementary accounting inequalities for consecutive entries of the table. Net gains have already paid one unit per active prime. -/

namespace SigmaQuarticLocal
noncomputable section
variable {g f l : Kind}

def Kind.net (g f : Kind) : ℤ :=
  match g with
  | .L | .S => 1
  | .F => -1
  | .N => if f=.F then 1 else 0
  | _ => 0

def Kind.forced (g f : Kind) : ℤ :=
  if g=.R ∧ f=.V then 1 else 0

lemma Kind.first (g f : Kind) (e : g.out=f.b) : max (-g.b) 0 ≤ |f.b| := by
  cases g <;> cases f <;> revert e <;> decide

lemma Kind.balance (g f : Kind) (p : g.out=f.b) :
    |g.b| ≤ -g.b+8*g.m+16*(|g.mass|+|f.mass|+g.forced f) := by
  cases g <;> cases f <;> revert p <;> decide

lemma Kind.gain (g f : Kind) :
    (if g=.S then (8:ℤ) else if g=.N ∧ f=.F then 4 else 0)
      ≤ 4*g.net f-g.mass := by
  cases g <;> cases f <;> decide

lemma Kind.pair (g f l : Kind) (p : g.allows f) :
    max (-f.mass) 0 ≤ (4*g.net f-g.mass)+(4*f.net l-f.mass) := by
  have a := g.gain f
  have b := f.gain l
  have c : f=.F → g=.N ∨ g=.S := by
    rintro rfl
    revert p
    cases g <;> simp [allows]
  cases f <;> norm_num [mass,Kind.b,Kind.d] at * <;> split_ifs at * <;> first | omega | simp_all

lemma Kind.cost (g f : Kind) : 0 ≤ 4*g.net f-g.mass := by
  have a := g.gain f
  split_ifs at a <;> omega

#print axioms Kind.first
#print axioms Kind.balance
#print axioms Kind.gain
#print axioms Kind.pair
#print axioms Kind.cost

end
end SigmaQuarticLocal

/- Rational polynomial evaluations commute with specialization. Minimal polynomials have a unit derivative at their reduction. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}
variable {g f : Kind} [CharZero K] [CharZero F]
open Polynomial

omit [CharZero K] in
lemma Scale.rat (v : Scale K F Γ) (q : ℚ) : v.R (q:K) (q:F) := by
  rw [Rat.cast_def,Rat.cast_def]
  exact (v.rint _).div (v.rnat _) (by exact_mod_cast q.den_nz)

lemma Scale.R.eval (a : v.R x u) (P : Polynomial ℚ) :
    v.R (aeval x P) (aeval u P) := by
  induction P using Polynomial.induction_on' with
  | add p q i j => rw [map_add,map_add];exact i.add j
  | monomial n a' =>
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X,
      map_mul,map_pow,aeval_C,aeval_X]
    exact (v.rat a').mul (a.pow n)

lemma Scale.R.simple (a : v.R x u) (q : IsAlgebraic ℚ u) :
    ∃ P : Polynomial ℚ, derivative P ≠ 0 ∧ v.R (aeval x P) 0 ∧
      v.At (aeval x (derivative P)) 0 := by
  let P := minpoly ℚ u
  have e : aeval u P=0 := minpoly.aeval _ _
  have h : P.Separable := (minpoly.irreducible q.isIntegral).separable
  have i := h.aeval_derivative_ne_zero e
  exact ⟨P,fun t => i (by rw [t,map_zero]),(a.eval P).cast rfl e,(a.eval _).unit i⟩

#print axioms Scale.rat
#print axioms Scale.R.eval
#print axioms Scale.R.simple

end
end SigmaQuarticLocal

/- Logarithmic charts in coordinates b,w and their inverse determinants relative to dlog b and dw divided by D. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}
variable {g f : Kind} [CharZero K] [CharZero F]
open Polynomial

inductive Chart
  | left | right | axis | norm
  | poly (P : Polynomial ℚ) (h : derivative P≠0)

def Chart.value (c : Chart) (A : Row K) : K :=
  match c with
  | .left => A.w
  | .right => A.w-1
  | .axis => A.Z
  | .norm => A.D
  | .poly P _ => aeval A.X P

def Chart.inverse (c : Chart) (A : Row K) : K :=
  match c with
  | .left => A.w/A.D
  | .right => (A.w-1)/A.D
  | .axis => A.Z/(2*A.D)
  | .norm => A.Z⁻¹
  | .poly P _ => aeval A.X P/(-2*A.Z*A.X*aeval A.X (derivative P))

def Paid (v : Scale K F Γ) (A : Row K) (i : ℤ) : Prop :=
  ∃ c : Chart,
    (v.At A.b 0 ∧ v.At (c.value A) 0 ∧ v.Ge (c.inverse A) i) ∨
    v.Ge (c.inverse A) (i+1) ∨ (i=0 ∧ v.R (c.inverse A) 0)

omit [CharZero F] in
lemma Cell.inactive (a : Cell v A .T) : Paid v A 0 := by
  rcases a.contact.or with h|h
  · exact ⟨.left,.inl ⟨a.coeff,h,(h.div a.norm).ge⟩⟩
  have q := (h.sub v.rone).unit (by simp)
  exact ⟨.right,.inl ⟨a.coeff,q,(q.div a.norm).ge⟩⟩

omit [CharZero F] in
lemma Cell.free (a : Cell v A .F) : Paid v A (-1) :=
  ⟨.left,.inr (.inl (a.contact.div a.norm))⟩

lemma Cell.low (a : Cell v A .L) : Paid v A 1 :=
  ⟨.axis,.inr (.inl (a.deriv.div (v.atwo.mul a.norm)))⟩

lemma Cell.rising (a : Cell v A g) (p : 0< g.m) : Paid v A (g.m-1) :=
  ⟨.norm,.inr (.inl (((a.high_deriv p).inv.ge).changeOrder (by omega)))⟩

lemma Cell.fallback (a : Cell v A g) (p : g=.N ∨ g=.R) : Paid v A (-1) := by
  exact ⟨.norm,.inr (.inl (a.axis p).inv.ge)⟩

#print axioms Cell.inactive
#print axioms Cell.free
#print axioms Cell.low
#print axioms Cell.rising
#print axioms Cell.fallback

end
end SigmaQuarticLocal

/- An algebraic reciprocal at a high row pays the local radical charge. A direct jump gives a further full order. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {v : Scale K F Γ} {x y z a b c d : K} {i j k : ℤ} {u r s : F}
variable {A B C : Row K}
variable {g f : Kind} [CharZero K] [CharZero F]
open Polynomial

lemma Cell.paid_high (a : Cell v A g) (p : g=.N ∨ g=.R)
    (q : IsAlgebraic ℚ (v.res A.X)) : Paid v A 0 := by
  have x₀ : v.At A.X 0 := by rcases p with rfl|rfl <;> exact a.recip
  obtain ⟨P,d,h,j⟩ := x₀.ge.red.simple q
  have i : v.At (-2*A.Z*A.X*aeval A.X (derivative P)) 0 :=
    ((v.atwo.neg.mul (a.axis p)).mul x₀).mul j
  have u := h.div i.ge.red i.res
  exact ⟨.poly P d,.inr (.inr ⟨rfl,u.cast rfl (zero_div _)⟩)⟩

lemma Cell.paid_jump (a : Cell v A .N) (h : Step A B) (b : Cell v B .F) :
    Paid v A 1 := by
  refine ⟨.poly (X+1) (by simp),.inr (.inl ?_)⟩
  simp only [Chart.inverse,map_add,aeval_X,map_one,derivative_X,
    derivative_one,add_zero,mul_one]
  exact (a.free_end h b).div ((v.atwo.neg.mul (a.axis (.inl rfl))).mul a.recip)

lemma Cell.coarse (a : Cell v A g) : Paid v A (-1) := by
  cases g with
  | N => exact a.fallback (.inl rfl)
  | R => exact a.fallback (.inr rfl)
  | L => exact ⟨.axis,.inr (.inl ((a.deriv.div (v.atwo.mul a.norm)).down (by decide)))⟩
  | S | V =>
    exact ⟨.norm,.inr (.inl ((a.high_deriv (by decide)).inv.nonneg (by decide)))⟩
  | F => exact a.free
  | T => exact ⟨.left,.inr (.inl (a.contact.div a.norm))⟩

theorem Cell.paid (a : Cell v A g) (h : Step A B) (b : Cell v B f)
    (q : g=.N ∨ g=.R → IsAlgebraic ℚ (v.res A.X)) : Paid v A (g.net f) := by
  cases g with
  | N =>
    by_cases t : f=.F
    · subst f
      exact a.paid_jump h b
    simp only [Kind.net,t,↓reduceIte]
    exact a.paid_high (.inl rfl) (q (.inl rfl))
  | R => exact a.paid_high (.inr rfl) (q (.inr rfl))
  | L => exact a.low
  | S | V => exact a.rising (by decide)
  | F => exact a.free
  | T => exact a.inactive

#print axioms Cell.paid_high
#print axioms Cell.paid_jump
#print axioms Cell.coarse
#print axioms Cell.paid

end
end SigmaQuarticLocal

/- A pair of chart choices controls the negative order of the second weight, with an absolute error at the cut. -/

namespace SigmaQuarticLocal
noncomputable section
variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ] [CharZero K] [CharZero F]
variable {v : Scale K F Γ} {Y : ℕ → Row K} {G : ℕ → Kind} {k i j m n t : ℕ}

lemma Trace.paid (h : Trace v Y G (k+1)) (p : v.At (Y (k+1)).b 0) (u : i< k) :
    Paid v (Y (i+1)) ((G (i+1)).net (G (i+2))) :=
  (h.cell (i+1) (by omega)).paid (h.step (i+1) (by omega)) (h.cell (i+2) (by omega))
    (h.alg p u.le)

lemma Kind.fee_fallback (g f l : Kind) (p : l.b≠0) :
    max (-f.mass) 0 ≤ (4*(-1)-g.mass)+(4*(-1)-f.mass)+5* |l.b| := by
  have j : |l.b|=4 := by cases l <;> revert p <;> decide
  rw [j]
  cases g <;> cases f <;> decide

theorem Trace.estimate (h : Trace v Y G (k+1)) (u : i+1< k) :
    ∃ r s : ℤ, Paid v (Y (i+1)) r ∧ Paid v (Y (i+2)) s ∧
      max (-(G (i+2)).mass) 0 ≤
        (4*r-(G (i+1)).mass)+(4*s-(G (i+2)).mass)+5* |(G (k+1)).b| := by
  have a := h.cell (i+1) (by omega)
  have b := h.cell (i+2) (by omega)
  by_cases p : (G (k+1)).b=0
  · have q := (h.cell (k+1) le_rfl).coeff.changeOrder p
    refine ⟨_,_,h.paid q (show i< k by omega),h.paid q u,?_⟩
    rw [p,abs_zero,mul_zero,add_zero]
    exact Kind.pair _ _ _ (a.allowed (h.step (i+1) (by omega)) b)
  exact ⟨-1,-1,a.coarse,b.coarse,Kind.fee_fallback _ _ _ p⟩

omit [CharZero K] in
lemma Trace.forced (h : Trace v Y G k) (u : i< k)
    (g : (G i).forced (G (i+1))≠0) : v.Ge ((Y i).U-1) 1 := by
  have a := h.cell i u.le
  have b := h.cell (i+1) u
  unfold Kind.forced at g
  split at g
  next e =>
    rw [e.1] at a
    rw [e.2] at b
    exact a.regular_end b (h.step i u)
  exact (g rfl).elim

#print axioms Trace.paid
#print axioms Kind.fee_fallback
#print axioms Trace.estimate
#print axioms Trace.forced

end
end SigmaQuarticLocal
