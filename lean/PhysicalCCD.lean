import PhysicalRoots
import Mathlib.Data.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
The seniority-zero determinant basis is (12,23,24,13,14,34). On the normalized
chart the six coordinates are (1,a,b,c,d,z), with z=a*d+b*c.
Rows L0,...,L4 are the reference and four pair-transfer projections of (tI−H)ψ.
All six-by-six Hamiltonian entries are integers.
-/
namespace PhysicalCCD

section
variable {K : Type*} [Field K] [CharZero K]

/-- Physical pair-transfer Hamiltonian, in the declared determinant basis. -/
def hamiltonian : Fin 6 → Fin 6 → ℤ :=
  ![![0,-3,4,-4,-1,0], ![-3,7,2,4,0,-1], ![4,2,-5,0,4,-4], ![-4,4,0,7,2,4], ![-1,0,4,2,3,-3], ![0,-1,-4,4,-3,0]]

theorem hamiltonian_symmetric (i j : Fin 6) : hamiltonian i j = hamiltonian j i := by
  fin_cases i <;> fin_cases j <;> decide

def L0 (t a b c d z : K) : K := 3*a - 4*b + 4*c + d + t + 0*z
def L1 (t a b c d z : K) : K := a*t - 7*a - 2*b - 4*c + z + 3 + 0*d
def L2 (t a b c d z : K) : K := -2*a + b*t + 5*b - 4*d + 4*z - 4 + 0*c
def L3 (t a b c d z : K) : K := -4*a + c*t - 7*c - 2*d - 4*z + 4 + 0*b
def L4 (t a b c d z : K) : K := -4*b - 2*c + d*t - 3*d + 3*z + 1 + 0*a

/-- The normalized Plücker equation and the five original projected rows. -/
def Projected (t a b c d z : K) : Prop :=
  L0 t a b c d z = 0 ∧ L1 t a b c d z = 0 ∧ L2 t a b c d z = 0 ∧
  L3 t a b c d z = 0 ∧ L4 t a b c d z = 0 ∧ z = a*d+b*c

/-- The original projected rows computed directly from the Hamiltonian matrix. -/
def ProjectedMatrix (t a b c d z : K) : Prop :=
  let w : Fin 6 → K := ![1,a,b,c,d,z]
  (∀ i : Fin 5, t*w i.castSucc = ∑ j : Fin 6, ((hamiltonian i.castSucc j : ℤ) : K)*w j) ∧
    z = a*d + b*c

/-- Actions on the reference, the four possible single pair transfers, and the
unique double pair transfer. Factors from independent transfers commute. -/
def pairExcite (a b c d : K) (u : Fin 6 → K) : Fin 6 → K :=
  ![0, a*u 0,b*u 0,c*u 0,d*u 0,a*u 4+b*u 3+c*u 2+d*u 1]

def refVector : Fin 6 → K := ![1,0,0,0,0,0]

omit [CharZero K] in
theorem excite_cubed (a b c d : K) (u : Fin 6 → K) :
    pairExcite a b c d (pairExcite a b c d (pairExcite a b c d u)) = 0 := by
  funext i; fin_cases i <;> simp [pairExcite,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail]

def expPair (a b c d : K) (u : Fin 6 → K) : Fin 6 → K :=
  fun i => u i + pairExcite a b c d u i + pairExcite a b c d (pairExcite a b c d u) i / 2

theorem ket_formula (a b c d : K) :
    expPair a b c d refVector = ![1,a,b,c,d,a*d+b*c] := by
  funext i; fin_cases i <;> simp [expPair,refVector,pairExcite,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail]; ring

def actH (u : Fin 6 → K) : Fin 6 → K := fun i => ∑ j, ((hamiltonian i j : ℤ) : K)*u j

/-- Energy row and four residuals of exp(-T) H exp(T) applied to the reference. -/
def Original (t a b c d : K) : Prop :=
  let w := expPair (-a) (-b) (-c) (-d) (actH (expPair a b c d refVector))
  w 0=t ∧ w 1=0 ∧ w 2=0 ∧ w 3=0 ∧ w 4=0

omit [CharZero K] in
theorem inverse_projected (a b c d : K) (w : Fin 6 → K) :
    let v := expPair (-a) (-b) (-c) (-d) w
    v 0 = w 0 ∧ v 1 = w 1-a*w 0 ∧ v 2 = w 2-b*w 0 ∧
    v 3 = w 3-c*w 0 ∧ v 4 = w 4-d*w 0 := by
  simp [expPair,pairExcite,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,
    Matrix.vecHead,Matrix.vecTail]; ring_nf; trivial

omit [CharZero K] in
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
    simp only [Fin.sum_univ_succ, hamiltonian, Matrix.cons_val_succ, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h2 h3 h4
    norm_num [Fin.sum_univ_succ, hamiltonian] at h0 h1 h2 h3 h4
    refine ⟨?_,?_,?_,?_,?_,hq⟩
    · unfold L0; linear_combination h0
    · unfold L1; linear_combination h1
    · unfold L2; linear_combination h2
    · unfold L3; linear_combination h3
    · unfold L4; linear_combination h4
  · rintro ⟨h0,h1,h2,h3,h4,hq⟩
    refine ⟨?_,hq⟩
    intro i
    unfold L0 L1 L2 L3 L4 at *
    fin_cases i <;> norm_num [Fin.sum_univ_succ, hamiltonian]
    · linear_combination h0
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4

def R (t : K) : K := 26*t^3 - 278*t^2 - 242*t + 4238

def Y1 (t : K) : K := t^4 - 13*t^3 - 233*t^2 + 1341*t + 488

def Y2 (t : K) : K := 4*t^4 - 54*t^3 - 32*t^2 + 402*t + 1840

def Y3 (t : K) : K := -4*t^4 + 30*t^3 + 320*t^2 - 2202*t + 1712

def Y4 (t : K) : K := 3*t^4 - 19*t^3 - 467*t^2 + 2155*t - 952

def Z (t : K) : K := -t^5 + 12*t^4 + 76*t^3 - 922*t^2 + 1621*t + 1230

def Fprime (t : K) : K := -104*t^7 + 2184*t^6 + 78*t^5 - 201310*t^4 + 619524*t^3 + 3269868*t^2 - 14348490*t + 10160586

omit [CharZero K] in
theorem constraint_identity (t : K) :
    R t * Z t - Y1 t * Y4 t - Y2 t * Y3 t = F t := by
  unfold R Z Y1 Y2 Y3 Y4 F; ring

theorem R_ne_of_root (t : K) (h : F t = 0) : R t ≠ 0 := by
  intro h'R
  have certificate : (-7919278452565246*t^2 + 49830511906313708*t + 290363583802864974)*F t + (-3959639226282623*t^7 + 77608916425994837*t^6 + 344138598777572534*t^5 - 10725168637777546664*t^4 + 70199291652753615*t^3 + 329617283564281856031*t^2 - 730609759765460851182*t - 83167495044387778692)*R t = 381353458077501859335168 := by
    unfold F R; ring
  rw [h,h'R] at certificate
  norm_num at certificate

theorem Fprime_ne_of_root (t : K) (h : F t = 0) : Fprime t ≠ 0 := by
  intro h'Fprime
  have certificate : (-2746514695822738088714206541370232*t^6 + 50423962541653908547645401729369464*t^5 + 141589645715026558277304817840462610*t^4 - 5019832339372688483565017971875440010*t^3 + 2199574007026240749293308766202828522*t^2 + 100375254677481402197100245977803258282*t - 77089524551784942320253593886385984092)*F t + (343314336977842261089275817671279*t^7 - 7332938328640265351723502669185020*t^6 - 20504351575106627093192772049252674*t^5 + 1021186479466476714989861043966977800*t^4 - 1259007606391888073844418543375275653*t^3 - 33952361137075351571526384964006340220*t^2 + 92480894474743023054561223731709075440*t + 28578428454152899898098452223441739352)*Fprime t = 95550158383112826074352148684116439782850560 := by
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

  · unfold R Y1; linear_combination (-t^3 + 13*t^2 + 113*t - 845) * h0 + (29*t^2 - 106*t - 679) * h1 + (-4*t^2 + 134*t - 502) * h2 + (4*t^2 + 94*t - 254) * h3 + (t^2 - 18*t + 557) * h4

  · unfold R Y2; linear_combination (-4*t^3 + 54*t^2 - 32*t - 546) * h0 + (12*t^2 + 6*t - 198) * h1 + (10*t^2 - 72*t + 122) * h2 + (16*t^2 - 48*t - 124) * h3 + (4*t^2 + 30*t - 262) * h4

  · unfold R Y3; linear_combination (4*t^3 - 30*t^2 - 256*t + 1482) * h0 + (-12*t^2 + 78*t + 258) * h1 + (16*t^2 - 240*t + 740) * h2 + (10*t^2 - 144*t + 290) * h3 + (-4*t^2 + 102*t - 686) * h4

  · unfold R Y4; linear_combination (-3*t^3 + 19*t^2 + 315*t - 1339) * h0 + (9*t^2 + 30*t + 213) * h1 + (-12*t^2 + 270*t - 966) * h2 + (12*t^2 + 102*t - 894) * h3 + (29*t^2 - 234*t + 25) * h4

  · unfold R Z; linear_combination (t^4 - 12*t^3 - 34*t^2 + 548*t - 1079) * h0 + (-3*t^3 + 7*t^2 + 19*t + 121) * h1 + (4*t^3 - 78*t^2 + 336*t - 310) * h2 + (-4*t^3 + 6*t^2 + 240*t - 866) * h3 + (-t^3 + 17*t^2 - 215*t + 631) * h4

theorem projected_iff {t a b c d z : K} : Projected t a b c d z ↔
    F t = 0 ∧ a=Y1 t/R t ∧ b=Y2 t/R t ∧ c=Y3 t/R t ∧ d=Y4 t/R t ∧ z=Z t/R t := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,hq⟩
    obtain ⟨ha,hb,hc,hd,hz⟩ := forward_coordinates h0 h1 h2 h3 h4
    have hf := constraint_identity t
    rw [←ha,←hb,←hc,←hd,←hz,hq] at hf
    have he : F t = 0 := by linear_combination -hf
    have hn := R_ne_of_root t he
    refine ⟨he, (eq_div_iff hn).2 ?_,(eq_div_iff hn).2 ?_,(eq_div_iff hn).2 ?_,
      (eq_div_iff hn).2 ?_,(eq_div_iff hn).2 ?_⟩ <;> first | simpa [mul_comm] using ha | simpa [mul_comm] using hb | simpa [mul_comm] using hc | simpa [mul_comm] using hd | simpa [mul_comm] using hz
  · rintro ⟨hf,rfl,rfl,rfl,rfl,rfl⟩
    have hn := R_ne_of_root t hf
    refine ⟨?_,?_,?_,?_,?_,?_⟩

    · apply (mul_left_cancel₀ hn : R t * _ = R t * _ → _)
      have h1 := div_mul_cancel₀ (Y1 t) hn
      have h2 := div_mul_cancel₀ (Y2 t) hn
      have h3 := div_mul_cancel₀ (Y3 t) hn
      have h4 := div_mul_cancel₀ (Y4 t) hn
      have h5 := div_mul_cancel₀ (Z t) hn
      unfold L0
      have iden : (3) * Y1 t + (-4) * Y2 t + (4) * Y3 t + (1) * Y4 t = (-t)*R t := by
        simp only [R,Y1,Y2,Y3,Y4,Z]; ring
      linear_combination iden + (3) * h1 + (-4) * h2 + (4) * h3 + (1) * h4

    · apply (mul_left_cancel₀ hn : R t * _ = R t * _ → _)
      have h1 := div_mul_cancel₀ (Y1 t) hn
      have h2 := div_mul_cancel₀ (Y2 t) hn
      have h3 := div_mul_cancel₀ (Y3 t) hn
      have h4 := div_mul_cancel₀ (Y4 t) hn
      have h5 := div_mul_cancel₀ (Z t) hn
      unfold L1
      have iden : (t - 7) * Y1 t + (-2) * Y2 t + (-4) * Y3 t + (1) * Z t = (-3)*R t := by
        simp only [R,Y1,Y2,Y3,Y4,Z]; ring
      linear_combination iden + (t - 7) * h1 + (-2) * h2 + (-4) * h3 + (1) * h5

    · apply (mul_left_cancel₀ hn : R t * _ = R t * _ → _)
      have h1 := div_mul_cancel₀ (Y1 t) hn
      have h2 := div_mul_cancel₀ (Y2 t) hn
      have h3 := div_mul_cancel₀ (Y3 t) hn
      have h4 := div_mul_cancel₀ (Y4 t) hn
      have h5 := div_mul_cancel₀ (Z t) hn
      unfold L2
      have iden : (-2) * Y1 t + (t + 5) * Y2 t + (-4) * Y4 t + (4) * Z t = (4)*R t := by
        simp only [R,Y1,Y2,Y3,Y4,Z]; ring
      linear_combination iden + (-2) * h1 + (t + 5) * h2 + (-4) * h4 + (4) * h5

    · apply (mul_left_cancel₀ hn : R t * _ = R t * _ → _)
      have h1 := div_mul_cancel₀ (Y1 t) hn
      have h2 := div_mul_cancel₀ (Y2 t) hn
      have h3 := div_mul_cancel₀ (Y3 t) hn
      have h4 := div_mul_cancel₀ (Y4 t) hn
      have h5 := div_mul_cancel₀ (Z t) hn
      unfold L3
      have iden : (-4) * Y1 t + (t - 7) * Y3 t + (-2) * Y4 t + (-4) * Z t = (-4)*R t := by
        simp only [R,Y1,Y2,Y3,Y4,Z]; ring
      linear_combination iden + (-4) * h1 + (t - 7) * h3 + (-2) * h4 + (-4) * h5

    · apply (mul_left_cancel₀ hn : R t * _ = R t * _ → _)
      have h1 := div_mul_cancel₀ (Y1 t) hn
      have h2 := div_mul_cancel₀ (Y2 t) hn
      have h3 := div_mul_cancel₀ (Y3 t) hn
      have h4 := div_mul_cancel₀ (Y4 t) hn
      have h5 := div_mul_cancel₀ (Z t) hn
      unfold L4
      have iden : (-4) * Y2 t + (-2) * Y3 t + (t - 3) * Y4 t + (3) * Z t = (-1)*R t := by
        simp only [R,Y1,Y2,Y3,Y4,Z]; ring
      linear_combination iden + (-4) * h2 + (-2) * h3 + (t - 3) * h4 + (3) * h5

    · have identity := constraint_identity t
      rw [hf] at identity
      field_simp [hn]
      linear_combination (R t) * identity

/-- Kernel of the differential, in the augmented coordinates (energy, four singles, double).
The five rows and the Plücker constraint are their exact first-order coefficient equations. -/
def Tangent (t a b c d z h va vb vc vd vz : K) : Prop :=
  h + 3*va - 4*vb + 4*vc + vd = 0 ∧
  a*h + t*va - 7*va - 2*vb - 4*vc + vz = 0 ∧
  b*h + t*vb - 2*va + 5*vb - 4*vd + 4*vz = 0 ∧
  c*h + t*vc - 4*va - 7*vc - 2*vd - 4*vz = 0 ∧
  d*h + t*vd - 4*vb - 2*vc - 3*vd + 3*vz = 0 ∧ vz = va*d+a*vd+vb*c+b*vc + 0*z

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

  have dr0 : R t * ((3)*va + (-4)*vb + (4)*vc + (1)*vd) + h * (R t) = 0 := by
    linear_combination (R t)*k0

  have dr1 : R t * ((t - 7)*va + (-2)*vb + (-4)*vc + (1)*vz) + h * (Y1 t) = 0 := by
    linear_combination (R t)*k1 - h*ha'

  have dr2 : R t * ((-2)*va + (t + 5)*vb + (-4)*vd + (4)*vz) + h * (Y2 t) = 0 := by
    linear_combination (R t)*k2 - h*hb'

  have dr3 : R t * ((-4)*va + (t - 7)*vc + (-2)*vd + (-4)*vz) + h * (Y3 t) = 0 := by
    linear_combination (R t)*k3 - h*hc'

  have dr4 : R t * ((-4)*vb + (-2)*vc + (t - 3)*vd + (3)*vz) + h * (Y4 t) = 0 := by
    linear_combination (R t)*k4 - h*hd'

  have d0 : R t^2 * va = h*(26*t^6 - 556*t^5 + 8946*t^4 - 46488*t^3 + 225838*t^2 - 1703580*t + 5801254) := by
    simp only [R,Y1,Y2,Y3,Y4] at dr0 dr1 dr2 dr3 dr4 ⊢
    linear_combination (-t^3 + 13*t^2 + 113*t - 845) * dr0 + (29*t^2 - 106*t - 679) * dr1 + (-4*t^2 + 134*t - 502) * dr2 + (4*t^2 + 94*t - 254) * dr3 + (t^2 - 18*t + 557) * dr4

  have d1 : R t^2 * vb = h*(104*t^6 - 2224*t^5 + 12940*t^4 + 73040*t^3 - 710576*t^2 + 751808*t + 2148956) := by
    simp only [R,Y1,Y2,Y3,Y4] at dr0 dr1 dr2 dr3 dr4 ⊢
    linear_combination (-4*t^3 + 54*t^2 - 32*t - 546) * dr0 + (12*t^2 + 6*t - 198) * dr1 + (10*t^2 - 72*t + 122) * dr2 + (16*t^2 - 48*t - 124) * dr3 + (4*t^2 + 30*t - 262) * dr4

  have d2 : R t^2 * vc = h*(-104*t^6 + 2224*t^5 - 13756*t^4 + 32176*t^3 - 441712*t^2 + 3664192*t - 8917772) := by
    simp only [R,Y1,Y2,Y3,Y4] at dr0 dr1 dr2 dr3 dr4 ⊢
    linear_combination (4*t^3 - 30*t^2 - 256*t + 1482) * dr0 + (-12*t^2 + 78*t + 258) * dr1 + (16*t^2 - 240*t + 740) * dr2 + (10*t^2 - 144*t + 290) * dr3 + (-4*t^2 + 102*t - 686) * dr4

  have d3 : R t^2 * vd = h*(78*t^6 - 1668*t^5 + 15246*t^4 - 52008*t^3 + 544794*t^2 - 4487604*t + 8902506) := by
    simp only [R,Y1,Y2,Y3,Y4] at dr0 dr1 dr2 dr3 dr4 ⊢
    linear_combination (-3*t^3 + 19*t^2 + 315*t - 1339) * dr0 + (9*t^2 + 30*t + 213) * dr1 + (-12*t^2 + 270*t - 966) * dr2 + (12*t^2 + 102*t - 894) * dr3 + (29*t^2 - 234*t + 25) * dr4

  have d4 : R t^2 * vz = h*(-52*t^7 + 1146*t^6 - 5704*t^5 - 27058*t^4 + 82348*t^3 + 1544086*t^2 - 7130992*t + 7167458) := by
    simp only [R,Y1,Y2,Y3,Y4] at dr0 dr1 dr2 dr3 dr4 ⊢
    linear_combination (t^4 - 12*t^3 - 34*t^2 + 548*t - 1079) * dr0 + (-3*t^3 + 7*t^2 + 19*t + 121) * dr1 + (4*t^3 - 78*t^2 + 336*t - 310) * dr2 + (-4*t^3 + 6*t^2 + 240*t - 866) * dr3 + (-t^3 + 17*t^2 - 215*t + 631) * dr4

  have dq : (R t) * vz = va * Y4 t + Y1 t * vd + vb * Y3 t + Y2 t * vc := by
    linear_combination (R t)*kq + va*hd' + vd*ha' + vb*hc' + vc*hb'

  have isolation : h*(R t * Fprime t - 2*(78*t^2 - 556*t - 242)*F t) = 0 := by
    simp only [R,Y1,Y2,Y3,Y4,Z,F,Fprime] at d0 d1 d2 d3 d4 dq ⊢
    linear_combination (26*t^3 - 278*t^2 - 242*t + 4238)^2 * dq - (26*t^3 - 278*t^2 - 242*t + 4238)*d4 + (3*t^4 - 19*t^3 - 467*t^2 + 2155*t - 952)*d0 + (t^4 - 13*t^3 - 233*t^2 + 1341*t + 488)*d3 + (-4*t^4 + 30*t^3 + 320*t^2 - 2202*t + 1712)*d1 + (4*t^4 - 54*t^3 - 32*t^2 + 402*t + 1840)*d2
  rw [hf] at isolation
  have vh : h = 0 := by
    simp [hn,hprime] at isolation
    exact isolation
  rw [vh] at d0 d1 d2 d3 d4
  exact ⟨vh, by simpa [hn] using d0, by simpa [hn] using d1, by simpa [hn] using d2,
    by simpa [hn] using d3, by simpa [hn] using d4⟩


theorem original_iff (t a b c d : K) : Original t a b c d ↔ Projected t a b c d (a*d+b*c) := by
  let u := actH (![1,a,b,c,d,a*d+b*c] : Fin 6 → K)
  have inv := inverse_projected a b c d u
  obtain ⟨h0,h1,h2,h3,h4⟩ := inv
  simp only [Original, ket_formula]
  change (expPair (-a) (-b) (-c) (-d) u 0=t ∧ expPair (-a) (-b) (-c) (-d) u 1=0 ∧
    expPair (-a) (-b) (-c) (-d) u 2=0 ∧ expPair (-a) (-b) (-c) (-d) u 3=0 ∧
    expPair (-a) (-b) (-c) (-d) u 4=0) ↔ _
  rw [h0,h1,h2,h3,h4]
  have u0 : u 0 = -3*a+4*b-4*c-d := by simp [u,actH,hamiltonian,Fin.sum_univ_succ]; ring
  have u1 : u 1 = -3+7*a+2*b+4*c-(a*d+b*c) := by simp [u,actH,hamiltonian,Fin.sum_univ_succ]; ring
  have u2 : u 2 = 4+2*a-5*b+4*d-4*(a*d+b*c) := by
    change u (Fin.succ (1 : Fin 5)) = _
    simp only [u,actH,Fin.sum_univ_succ,hamiltonian,Matrix.cons_val_succ,Matrix.cons_val_zero,Matrix.cons_val_one]
    norm_num; ring
  have u3 : u 3 = -4+4*a+7*c+2*d+4*(a*d+b*c) := by
    change u (Fin.succ (Fin.succ (1 : Fin 4))) = _
    simp only [u,actH,Fin.sum_univ_succ,hamiltonian,Matrix.cons_val_succ,Matrix.cons_val_zero,Matrix.cons_val_one]
    norm_num; ring
  have u4 : u 4 = -1+4*b+2*c+3*d-3*(a*d+b*c) := by
    change u (Fin.succ (Fin.succ (Fin.succ (1 : Fin 3)))) = _
    simp only [u,actH,Fin.sum_univ_succ,hamiltonian,Matrix.cons_val_succ,Matrix.cons_val_zero,Matrix.cons_val_one]
    norm_num; ring
  rw [u0,u1,u2,u3,u4]
  simp only [Projected,L0,L1,L2,L3,L4,and_true]
  constructor
  · rintro ⟨e,ha,hb,hc,hd⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · linear_combination -e
    · linear_combination -ha - a*e
    · linear_combination -hb - b*e
    · linear_combination -hc - c*e
    · linear_combination -hd - d*e
  · rintro ⟨e,ha,hb,hc,hd⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · linear_combination -e
    · linear_combination -ha + a*e
    · linear_combination -hb + b*e
    · linear_combination -hc + c*e
    · linear_combination -hd + d*e


/-- Finite-energy homogeneous projected equations at reference coefficient zero. -/
def Boundary (t a b c d z : K) : Prop :=
  3*a - 4*b + 4*c + d=0 ∧
  a*t - 7*a - 2*b - 4*c + z=0 ∧
  -2*a + b*t + 5*b - 4*d + 4*z=0 ∧
  -4*a + c*t - 7*c - 2*d - 4*z=0 ∧
  -4*b - 2*c + d*t - 3*d + 3*z=0 ∧
  a*d + b*c=0
theorem physical_homogeneous_boundary_zero {t a b c d z : K} (h : Boundary t a b c d z) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ z=0 := by
  obtain ⟨h0,h1,h2,h3,h4,hq⟩ := h
  have d0 : R t*a=0 := by
    unfold R; linear_combination (-t^3 + 13*t^2 + 113*t - 845) * h0 + (29*t^2 - 106*t - 679) * h1 + (-4*t^2 + 134*t - 502) * h2 + (4*t^2 + 94*t - 254) * h3 + (t^2 - 18*t + 557) * h4
  have d1 : R t*b=0 := by
    unfold R; linear_combination (-4*t^3 + 54*t^2 - 32*t - 546) * h0 + (12*t^2 + 6*t - 198) * h1 + (10*t^2 - 72*t + 122) * h2 + (16*t^2 - 48*t - 124) * h3 + (4*t^2 + 30*t - 262) * h4
  have d2 : R t*c=0 := by
    unfold R; linear_combination (4*t^3 - 30*t^2 - 256*t + 1482) * h0 + (-12*t^2 + 78*t + 258) * h1 + (16*t^2 - 240*t + 740) * h2 + (10*t^2 - 144*t + 290) * h3 + (-4*t^2 + 102*t - 686) * h4
  have d3 : R t*d=0 := by
    unfold R; linear_combination (-3*t^3 + 19*t^2 + 315*t - 1339) * h0 + (9*t^2 + 30*t + 213) * h1 + (-12*t^2 + 270*t - 966) * h2 + (12*t^2 + 102*t - 894) * h3 + (29*t^2 - 234*t + 25) * h4
  have d4 : R t*z=0 := by
    unfold R; linear_combination (t^4 - 12*t^3 - 34*t^2 + 548*t - 1079) * h0 + (-3*t^3 + 7*t^2 + 19*t + 121) * h1 + (4*t^3 - 78*t^2 + 336*t - 310) * h2 + (-4*t^3 + 6*t^2 + 240*t - 866) * h3 + (-t^3 + 17*t^2 - 215*t + 631) * h4
  by_cases hr : R t = 0
  ·
    have k0 : (t^4 - 12*t^3 - 34*t^2 + 548*t - 1079)*a=(-t^3 + 13*t^2 + 113*t - 845)*z := by
      linear_combination (t^3 - 5*t^2 - 49*t + 197) * h1 + (2*t^2 - 20*t + 66) * h2 + (4*t^2 + 8*t - 108) * h3 + (16*t - 16) * h4
    have k1 : (t^4 - 12*t^3 - 34*t^2 + 548*t - 1079)*b=(-4*t^3 + 54*t^2 - 32*t - 546)*z := by
      linear_combination (2*t^2 - 20*t + 66) * h1 + (t^3 - 17*t^2 + 71*t - 71) * h2 + (16*t - 80) * h3 + (4*t^2 - 56*t + 148) * h4
    have k2 : (t^4 - 12*t^3 - 34*t^2 + 548*t - 1079)*c=(4*t^3 - 30*t^2 - 256*t + 1482)*z := by
      linear_combination (4*t^2 + 8*t - 108) * h1 + (16*t - 80) * h2 + (t^3 - 5*t^2 - 49*t + 229) * h3 + (2*t^2 - 4*t - 46) * h4
    have k3 : (t^4 - 12*t^3 - 34*t^2 + 548*t - 1079)*d=(-3*t^3 + 19*t^2 + 315*t - 1339)*z := by
      linear_combination (16*t - 16) * h1 + (4*t^2 - 56*t + 148) * h2 + (2*t^2 - 4*t - 46) * h3 + (t^3 - 9*t^2 - 41*t + 193) * h4
    have kn : (-13*t^6 + 278*t^5 - 1131*t^4 - 10860*t^3 + 106733*t^2 - 325130*t + 322283)*z^2=0 := by
      linear_combination (t^4 - 12*t^3 - 34*t^2 + 548*t - 1079)^2*hq - (t^4 - 12*t^3 - 34*t^2 + 548*t - 1079)*d*k0 - (-t^3 + 13*t^2 + 113*t - 845)*z*k3 - (t^4 - 12*t^3 - 34*t^2 + 548*t - 1079)*c*k1 - (-4*t^3 + 54*t^2 - 32*t - 546)*z*k2
    have mnz : (t^4 - 12*t^3 - 34*t^2 + 548*t - 1079 : K) ≠ 0 := by
      intro hh
      have cert : (537055*t^3 - 4049969*t^2 - 35934579*t + 133170581)*R t + (-13963430*t^2 + 87039324*t + 508090250)*(t^4 - 12*t^3 - 34*t^2 + 548*t - 1079) = 16147542528 := by unfold R; ring
      rw [hr,hh] at cert
      norm_num at cert
    have nnz : (-13*t^6 + 278*t^5 - 1131*t^4 - 10860*t^3 + 106733*t^2 - 325130*t + 322283 : K) ≠ 0 := by
      intro hh
      have cert : (11219452101*t^5 - 188255587165*t^4 + 125437003068*t^3 + 9801336599440*t^2 - 47542687316041*t + 67394346002165)*R t + (22438904202*t^2 - 136587506324*t - 805263039026)*(-13*t^6 + 278*t^5 - 1131*t^4 - 10860*t^3 + 106733*t^2 - 325130*t + 322283) = 26094650350758912 := by unfold R; ring
      rw [hr,hh] at cert
      norm_num at cert
    have hz2 : z^2=0 := (mul_eq_zero.mp kn).resolve_left nnz
    have hz : z=0 := by simpa using hz2
    exact ⟨by simpa [mnz,hz] using k0,by simpa [mnz,hz] using k1,
      by simpa [mnz,hz] using k2,by simpa [mnz,hz] using k3,hz⟩
  · exact ⟨by simpa [hr] using d0,by simpa [hr] using d1,by simpa [hr] using d2,
      by simpa [hr] using d3,by simpa [hr] using d4⟩
#print axioms physical_homogeneous_boundary_zero

end

structure Point (K : Type*) where
  energy : K
  a : K
  b : K
  c : K
  d : K

def fromEnergy {K : Type*} [Field K] (t : K) : Point K :=
  ⟨t,Y1 t/R t,Y2 t/R t,Y3 t/R t,Y4 t/R t⟩

def Solution {K : Type*} [Field K] (p : Point K) : Prop :=
  Original p.energy p.a p.b p.c p.d

theorem original_solution_iff {K : Type*} [Field K] [CharZero K] (p : Point K) :
    Solution p ↔ F p.energy=0 ∧ p=fromEnergy p.energy := by
  rcases p with ⟨e,a,b,c,d⟩
  change Original e a b c d ↔ _
  rw [original_iff]
  constructor
  · intro hp
    obtain ⟨hf,h1,h2,h3,h4,_⟩ := projected_iff.mp hp
    refine ⟨hf,?_⟩
    simp [fromEnergy,h1,h2,h3,h4]
  · rintro ⟨hf,he⟩
    simp only [fromEnergy, Point.mk.injEq, true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    have hp : Projected e (Y1 e/R e) (Y2 e/R e) (Y3 e/R e) (Y4 e/R e) (Z e/R e) :=
      projected_iff.mpr ⟨hf,rfl,rfl,rfl,rfl,rfl⟩
    have hz := hp.2.2.2.2.2
    rwa [←hz]

/-- The original two-pair similarity-transformed projective equations have exactly
two distinct real (energy, amplitude) tuples. Every complex solution is regular. -/
theorem physical_two_real :
    (∃ x : Fin 2 → Point ℝ, Function.Injective x ∧
        ∀ p : Point ℝ, Solution p ↔ ∃ i, p=x i) ∧
    (∀ p : Point ℂ, Solution p → ∀ h va vb vc vd vz : ℂ,
      Tangent p.energy p.a p.b p.c p.d (p.a*p.d+p.b*p.c) h va vb vc vd vz →
      h=0 ∧ va=0 ∧ vb=0 ∧ vc=0 ∧ vd=0 ∧ vz=0) := by
  obtain ⟨r,hinj,hr⟩ := exactlyTwoReal
  constructor
  · refine ⟨fun i => fromEnergy (r i),?_,?_⟩
    · intro i j h
      exact hinj (congrArg Point.energy h)
    · intro p
      constructor
      · intro hp
        obtain ⟨hf,hcoord⟩ := (original_solution_iff p).1 hp
        obtain ⟨i,he⟩ := (hr p.energy).1 hf
        exact ⟨i,hcoord.trans (congrArg fromEnergy he)⟩
      · rintro ⟨i,rfl⟩
        exact (original_solution_iff _).2 ⟨(hr _).2 ⟨i,rfl⟩,rfl⟩
  · intro p hp h va vb vc vd vz ht
    exact tangent_zero ((original_iff _ _ _ _ _).1 hp) ht

#print axioms excite_cubed
#print axioms ket_formula
#print axioms hamiltonian_symmetric
#print axioms original_iff
#print axioms projected_iff
#print axioms original_solution_iff
#print axioms tangent_zero
#print axioms physical_two_real

end PhysicalCCD
