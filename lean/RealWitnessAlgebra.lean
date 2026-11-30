import RealPolynomial
import Mathlib.Data.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
The orthonormal signed Plücker basis is (12,23,24,13,−14,34). On the normalized
chart the six coordinates are (1,a,b,c,d,z), with z=a*d+b*c.
Rows L0,...,L4 are the reference and four singles projections of (tI−H)ψ.
Row zero is multiplied by 2 to use integer coefficients.
-/
namespace RealWitness

section
variable {K : Type*} [Field K] [CharZero K]

/-- Twice the signed symmetric Hamiltonian, in the declared basis. -/
def twiceH : Fin 6 → Fin 6 → ℤ :=
  ![![0,-8,6,-4,-8,1], ![-8,10,-8,0,0,-8], ![6,-8,-4,0,0,-4],
    ![-4,0,0,8,-8,6], ![-8,0,0,-8,-10,-8], ![1,-8,-4,6,-8,0]]

theorem twiceH_symmetric (i j : Fin 6) : twiceH i j = twiceH j i := by
  fin_cases i <;> fin_cases j <;> decide

def L0 (t a b c d z : K) : K := 2*t + 8*a - 6*b + 4*c + 8*d - z
def L1 (t a b c d z : K) : K := (t-5)*a + 4*b + 4*z + 4 + 0*c + 0*d
def L2 (t a b c d z : K) : K := 4*a + (t+2)*b + 2*z - 3 + 0*c + 0*d
def L3 (t a b c d z : K) : K := (t-4)*c + 4*d - 3*z + 2 + 0*a + 0*b
def L4 (t a b c d z : K) : K := 4*c + (t+5)*d + 4*z + 4 + 0*a + 0*b

/-- The normalized Plücker equation and the five original projected rows. -/
def Projected (t a b c d z : K) : Prop :=
  L0 t a b c d z = 0 ∧ L1 t a b c d z = 0 ∧ L2 t a b c d z = 0 ∧
  L3 t a b c d z = 0 ∧ L4 t a b c d z = 0 ∧ z = a*d+b*c

/-- The original projected rows computed directly from the Hamiltonian matrix. -/
def ProjectedMatrix (t a b c d z : K) : Prop :=
  let w : Fin 6 → K := ![1,a,b,c,d,z]
  (∀ i : Fin 5, 2*t*w i.castSucc = ∑ j : Fin 6, ((twiceH i.castSucc j : ℤ) : K)*w j) ∧
    z = a*d + b*c

theorem matrix_iff (t a b c d z : K) : ProjectedMatrix t a b c d z ↔ Projected t a b c d z := by
  simp only [ProjectedMatrix, Projected]
  constructor
  · rintro ⟨h,hq⟩
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    rw [show (2 : Fin 5).castSucc = (2 : Fin 6) from rfl] at h2
    rw [show (3 : Fin 5).castSucc = (3 : Fin 6) from rfl] at h3
    rw [show (4 : Fin 5).castSucc = (4 : Fin 6) from rfl] at h4
    rw [show (2 : Fin 6) = Fin.succ (1 : Fin 5) from rfl] at h2
    rw [show (3 : Fin 6) = Fin.succ (Fin.succ (1 : Fin 4)) from rfl] at h3
    rw [show (4 : Fin 6) = Fin.succ (Fin.succ (Fin.succ (1 : Fin 3))) from rfl] at h4
    simp only [Fin.sum_univ_succ, twiceH, Matrix.cons_val_succ, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h2 h3 h4
    norm_num [Fin.sum_univ_succ, twiceH] at h0 h1 h2 h3 h4
    refine ⟨?_,?_,?_,?_,?_,hq⟩
    · unfold L0; linear_combination h0
    · unfold L1; linear_combination (1/2:K)*h1
    · unfold L2; linear_combination (1/2:K)*h2
    · unfold L3; linear_combination (1/2:K)*h3
    · unfold L4; linear_combination (1/2:K)*h4
  · rintro ⟨h0,h1,h2,h3,h4,hq⟩
    refine ⟨?_,hq⟩
    intro i
    unfold L0 L1 L2 L3 L4 at *
    fin_cases i <;> norm_num [Fin.sum_univ_succ, twiceH]
    · linear_combination h0
    · linear_combination 2*h1
    · linear_combination 2*h2
    · linear_combination 2*h3
    · linear_combination 2*h4

def R (t : K) : K := t^4 + 38*t^3 - 105*t^2 - 534*t - 624

def Y1 (t : K) : K := -8*t^4 - 12*t^3 + 464*t^2 - 396*t - 480

def Y2 (t : K) : K := -4*t^4 + 51*t^3 + 500*t^2 - 3739*t - 336

def Y3 (t : K) : K := 6*t^4 + 42*t^3 - 680*t^2 - 3338*t - 206

def Y4 (t : K) : K := -8*t^4 + 28*t^3 + 420*t^2 - 96*t + 376

def Z (t : K) : K := 2*t^5 - 4*t^4 - 220*t^3 + 284*t^2 + 3898*t + 360

def Fprime (t : K) : K := 9*t^8 + 128*t^7 - 2072*t^6 - 27534*t^5 + 123880*t^4 + 1442664*t^3 - 1545108*t^2 - 14913690*t - 2206789

theorem constraint_identity (t : K) :
    R t * Z t - Y1 t * Y4 t - Y2 t * Y3 t = 2 * F t := by
  unfold R Z Y1 Y2 Y3 Y4 F; ring

theorem R_ne_of_root (t : K) (h : F t = 0) : R t ≠ 0 := by
  intro h'R
  have certificate : (20462408083920872885317*t^3 + 750519368522795875405287*t^2 - 3209707268587977271407642*t - 9454126627405473890869392)*F t + (-20462408083920872885317*t^8 - 300346390676536671928313*t^7 + 6522880161960523519294491*t^6 + 86532423612323584617653528*t^5 - 638133761527745417889573168*t^4 - 6871941609725381178606749298*t^3 + 20399106074834955450153020594*t^2 + 147510125761581602334297976859*t - 132960868808276603518506753648)*R t = 83503517666618962099473818370048 := by
    unfold F R; ring
  rw [h,h'R] at certificate
  norm_num at certificate

theorem Fprime_ne_of_root (t : K) (h : F t = 0) : Fprime t ≠ 0 := by
  intro h'Fprime
  have certificate : (-893007909053392566759016777667473667779936571343257511*t^7 - 12547791054890183072943641038400522372746344922764725416*t^6 + 207600047345554635738699597969665633736148331002709377041*t^5 + 2695181768475514595829324778594987921464883287111055223658*t^4 - 12718628684401858767807256739893529922290676900668902503623*t^3 - 140747285119426600186923645300365020086457814219031876394766*t^2 + 175113057085309355825206836659045870295673238927156689418101*t + 1444065886479638048007176932017159818801101216170848922378040)*F t + (99223101005932507417668530851941518642215174593695279*t^8 + 1570595630109455910180704170225731852335754190695983320*t^7 - 29623522990759345273999027267611147989708303556336360057*t^6 - 450094224599618549543620469639214247777911716732337262123*t^5 + 2530425405067805830149815430672221306983035195077075863527*t^4 + 35311408535081148535326149686861255402942764432183896571243*t^3 - 56670267587626218701093841877724059057364284364977627718653*t^2 - 727977230939626701345440345385139398652890094950593704682152*t - 106625749700479097825643844376114677404034266271783069784448)*Fprime t = 153439324583012846146123907764732977025574548689348805074785885952 := by
    unfold F Fprime; ring
  rw [h,h'Fprime] at certificate
  norm_num at certificate

omit [CharZero K] in
private theorem forward_coordinates {t a b c d z : K}
    (h0 : L0 t a b c d z = 0) (h1 : L1 t a b c d z = 0)
    (h2 : L2 t a b c d z = 0) (h3 : L3 t a b c d z = 0) (h4 : L4 t a b c d z = 0) :
    R t*a=Y1 t ∧ R t*b=Y2 t ∧ R t*c=Y3 t ∧ R t*d=Y4 t ∧ R t*z=Z t := by
  simp only [L0,L1,L2,L3,L4] at h0 h1 h2 h3 h4
  refine ⟨?_,?_,?_,?_,?_⟩

  · unfold R Y1; linear_combination (4*t^3 + 4*t^2 - 144*t) * h0 + (t^3 + 11*t^2 - 162*t + 48) * h1 + (20*t^2 - 60*t - 96) * h2 + (-16*t^2 + 48*t) * h3 + (-32*t^2 + 192*t) * h4

  · unfold R Y2; linear_combination (2*t^3 - 24*t^2 - 98*t + 936) * h0 + (-20*t^2 - 100*t + 1344) * h1 + (t^3 + 48*t^2 - 265*t - 192) * h2 + (-8*t^2 + 128*t - 312) * h3 + (-16*t^2 + 304*t - 1248) * h4

  · unfold R Y3; linear_combination (-3*t^3 - 22*t^2 + 171*t + 806) * h0 + (24*t^2 + 368*t + 1240) * h1 + (-18*t^2 - 192*t - 62) * h2 + (t^3 + 54*t^2 + 119*t - 182) * h3 + (20*t^2 - 140*t - 1144) * h4

  · unfold R Y4; linear_combination (4*t^3 - 16*t^2 - 92*t + 104) * h0 + (-32*t^2 - 128*t + 160) * h1 + (24*t^2 - 16*t - 8) * h2 + (-20*t^2 - 20*t - 104) * h3 + (t^3 + t^2 + 98*t - 208) * h4

  · unfold R Z; linear_combination (-t^4 + 2*t^3 + 65*t^2 - 82*t - 936) * h0 + (8*t^3 + 48*t^2 - 248*t - 1440) * h1 + (-6*t^3 - 8*t^2 + 214*t + 72) * h2 + (4*t^3 - 24*t^2 - 68*t + 312) * h3 + (8*t^3 - 72*t^2 - 64*t + 1248) * h4

theorem projected_iff {t a b c d z : K} : Projected t a b c d z ↔
    F t = 0 ∧ a=Y1 t/R t ∧ b=Y2 t/R t ∧ c=Y3 t/R t ∧ d=Y4 t/R t ∧ z=Z t/R t := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,hq⟩
    obtain ⟨ha,hb,hc,hd,hz⟩ := forward_coordinates h0 h1 h2 h3 h4
    have hf := constraint_identity t
    rw [←ha,←hb,←hc,←hd,←hz,hq] at hf
    have he : F t = 0 := by linear_combination -(1/2:K)*hf
    have hn := R_ne_of_root t he
    refine ⟨he, (eq_div_iff hn).2 ?_,(eq_div_iff hn).2 ?_,(eq_div_iff hn).2 ?_,
      (eq_div_iff hn).2 ?_,(eq_div_iff hn).2 ?_⟩ <;> first | simpa [mul_comm] using ha | simpa [mul_comm] using hb | simpa [mul_comm] using hc | simpa [mul_comm] using hd | simpa [mul_comm] using hz
  · rintro ⟨hf,rfl,rfl,rfl,rfl,rfl⟩
    have hn := R_ne_of_root t hf
    refine ⟨?_,?_,?_,?_,?_,?_⟩

    · unfold L0; field_simp [hn]; simp only [R,Y1,Y2,Y3,Y4,Z]; ring

    · unfold L1; field_simp [hn]; simp only [R,Y1,Y2,Y3,Y4,Z]; ring

    · unfold L2; field_simp [hn]; simp only [R,Y1,Y2,Y3,Y4,Z]; ring

    · unfold L3; field_simp [hn]; simp only [R,Y1,Y2,Y3,Y4,Z]; ring

    · unfold L4; field_simp [hn]; simp only [R,Y1,Y2,Y3,Y4,Z]; ring

    · have identity := constraint_identity t
      rw [hf] at identity
      field_simp [hn]
      linear_combination (R t) * identity

/-- Kernel of the differential, in the augmented coordinates (energy, four singles, double).
The five rows and the Plücker constraint are their exact first-order coefficient equations. -/
def Tangent (t a b c d z h va vb vc vd vz : K) : Prop :=
  2*h + 8*va - 6*vb + 4*vc + 8*vd - vz = 0 ∧
  h*a + (t-5)*va + 4*vb + 4*vz = 0 ∧
  h*b + 4*va + (t+2)*vb + 2*vz = 0 ∧
  h*c + (t-4)*vc + 4*vd - 3*vz = 0 ∧
  h*d + 4*vc + (t+5)*vd + 4*vz = 0 ∧ vz = va*d+a*vd+vb*c+b*vc + 0*z

theorem tangent_zero {t a b c d z h va vb vc vd vz : K}
    (hs : Projected t a b c d z) (ht : Tangent t a b c d z h va vb vc vd vz) :
    h=0 ∧ va=0 ∧ vb=0 ∧ vc=0 ∧ vd=0 ∧ vz=0 := by
  obtain ⟨hf,ha,hb,hc,hd,hz⟩ := projected_iff.mp hs
  have hn := R_ne_of_root t hf
  have hprime := Fprime_ne_of_root t hf
  obtain ⟨k0,k1,k2,k3,k4,kq⟩ := ht
  simp only [zero_mul, add_zero] at kq
  have ha' := (eq_div_iff hn).1 ha
  have hb' := (eq_div_iff hn).1 hb
  have hc' := (eq_div_iff hn).1 hc
  have hd' := (eq_div_iff hn).1 hd

  have dr0 : R t * ((8)*va + (-6)*vb + (4)*vc + (8)*vd + (-1)*vz) + h * (2 * R t) = 0 := by
    linear_combination (R t)*k0

  have dr1 : R t * ((t - 5)*va + (4)*vb + (4)*vz) + h * (Y1 t) = 0 := by
    linear_combination (R t)*k1 - h*ha'

  have dr2 : R t * ((4)*va + (t + 2)*vb + (2)*vz) + h * (Y2 t) = 0 := by
    linear_combination (R t)*k2 - h*hb'

  have dr3 : R t * ((t - 4)*vc + (4)*vd + (-3)*vz) + h * (Y3 t) = 0 := by
    linear_combination (R t)*k3 - h*hc'

  have dr4 : R t * ((4)*vc + (t + 5)*vd + (4)*vz) + h * (Y4 t) = 0 := by
    linear_combination (R t)*k4 - h*hd'

  have d0 : R t^2 * va = h*(-292*t^6 + 752*t^5 - 2368*t^4 + 64800*t^3 - 212172*t^2 - 679872*t - 9216) := by
    simp only [R,Y1,Y2,Y3,Y4] at dr0 dr1 dr2 dr3 dr4 ⊢
    linear_combination (4*t^3 + 4*t^2 - 144*t) * dr0 + (t^3 + 11*t^2 - 162*t + 48) * dr1 + (20*t^2 - 60*t - 96) * dr2 + (-16*t^2 + 48*t) * dr3 + (-32*t^2 + 192*t) * dr4

  have d1 : R t^2 * vb = h*(-203*t^6 - 160*t^5 - 6730*t^4 + 241024*t^3 - 716763*t^2 - 694560*t + 2153712) := by
    simp only [R,Y1,Y2,Y3,Y4] at dr0 dr1 dr2 dr3 dr4 ⊢
    linear_combination (2*t^3 - 24*t^2 - 98*t + 936) * dr0 + (-20*t^2 - 100*t + 1344) * dr1 + (t^3 + 48*t^2 - 265*t - 192) * dr2 + (-8*t^2 + 128*t - 312) * dr3 + (-16*t^2 + 304*t - 1248) * dr4

  have d2 : R t^2 * vc = h*(186*t^6 + 100*t^5 + 21832*t^4 + 194680*t^3 - 42510*t^2 + 805380*t + 1972908) := by
    simp only [R,Y1,Y2,Y3,Y4] at dr0 dr1 dr2 dr3 dr4 ⊢
    linear_combination (-3*t^3 - 22*t^2 + 171*t + 806) * dr0 + (24*t^2 + 368*t + 1240) * dr1 + (-18*t^2 - 192*t - 62) * dr2 + (t^3 + 54*t^2 + 119*t - 182) * dr3 + (20*t^2 - 140*t - 1144) * dr4

  have d3 : R t^2 * vd = h*(-332*t^6 + 840*t^5 - 5796*t^4 - 4144*t^3 - 329640*t^2 - 445200*t + 260688) := by
    simp only [R,Y1,Y2,Y3,Y4] at dr0 dr1 dr2 dr3 dr4 ⊢
    linear_combination (4*t^3 - 16*t^2 - 92*t + 104) * dr0 + (-32*t^2 - 128*t + 160) * dr1 + (24*t^2 - 16*t - 8) * dr2 + (-20*t^2 - 20*t - 104) * dr3 + (t^3 + t^2 + 98*t - 208) * dr4

  have d4 : R t^2 * vz = h*(2*t^8 + 152*t^7 - 562*t^6 - 4000*t^5 + 782*t^4 - 52744*t^3 + 628434*t^2 - 278832*t - 2240112) := by
    simp only [R,Y1,Y2,Y3,Y4] at dr0 dr1 dr2 dr3 dr4 ⊢
    linear_combination (-t^4 + 2*t^3 + 65*t^2 - 82*t - 936) * dr0 + (8*t^3 + 48*t^2 - 248*t - 1440) * dr1 + (-6*t^3 - 8*t^2 + 214*t + 72) * dr2 + (4*t^3 - 24*t^2 - 68*t + 312) * dr3 + (8*t^3 - 72*t^2 - 64*t + 1248) * dr4

  have dq : (R t) * vz = va * Y4 t + Y1 t * vd + vb * Y3 t + Y2 t * vc := by
    linear_combination (R t)*kq + va*hd' + vd*ha' + vb*hc' + vc*hb'

  have isolation : 2*h*(R t * Fprime t - 2*(4*t^3 + 114*t^2 - 210*t - 534)*F t) = 0 := by
    simp only [R,Y1,Y2,Y3,Y4,Z,F,Fprime] at d0 d1 d2 d3 d4 dq ⊢
    linear_combination (t^4 + 38*t^3 - 105*t^2 - 534*t - 624)^2 * dq - (t^4 + 38*t^3 - 105*t^2 - 534*t - 624)*d4 + (-8*t^4 + 28*t^3 + 420*t^2 - 96*t + 376)*d0 + (-8*t^4 - 12*t^3 + 464*t^2 - 396*t - 480)*d3 + (6*t^4 + 42*t^3 - 680*t^2 - 3338*t - 206)*d1 + (-4*t^4 + 51*t^3 + 500*t^2 - 3739*t - 336)*d2
  rw [hf] at isolation
  have vh : h = 0 := by
    simp [hn,hprime] at isolation
    exact isolation
  rw [vh] at d0 d1 d2 d3 d4
  exact ⟨vh, by simpa [hn] using d0, by simpa [hn] using d1, by simpa [hn] using d2,
    by simpa [hn] using d3, by simpa [hn] using d4⟩

end
end RealWitness
