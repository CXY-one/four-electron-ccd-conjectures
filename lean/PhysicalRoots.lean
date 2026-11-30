import PhysicalPolynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Data.Matrix.Notation

namespace PhysicalCCD
noncomputable section

private def slope (x : ℝ) := -104*x^7+2184*x^6+78*x^5-201310*x^4+
  619524*x^3+3269868*x^2-14348490*x+10160586

private theorem Fcont : Continuous (F (K:=ℝ)) := by unfold F; fun_prop

private theorem Fslope (x : ℝ) : deriv (F (K:=ℝ)) x=slope x := by
  have idd : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have c (k : ℝ) := hasDerivAt_const x k
  have h := (((((((((idd.pow 8).const_mul (-13)).add ((idd.pow 7).const_mul 312)).add
    ((idd.pow 6).const_mul 13)).sub ((idd.pow 5).const_mul 40262)).add
    ((idd.pow 4).const_mul 154881)).add ((idd.pow 3).const_mul 1089956)).sub
    ((idd.pow 2).const_mul 7174245)).add (idd.const_mul 10160586)).add (c 2527236)
  convert h.deriv using 1; unfold slope; ring

private theorem sign0 (x : ℝ) (hb : x < -9) : F x < 0 := by
  have hR : 0 < -9-x := sub_pos.mpr hb
  have ident : 1*(-F x) = 115989696*1 + 285218496*(-9-x)^1 + 246875088*(-9-x)^2 + 77346272*(-9-x)^3 + 11948724*(-9-x)^4 + 1020460*(-9-x)^5 + 49127*(-9-x)^6 + 1248*(-9-x)^7 + 13*(-9-x)^8 := by unfold F; ring
  have pos : 0 < 1*(-F x) := by rw [ident]; positivity
  linarith only [pos]

private theorem sign1 (x : ℝ) (ha : -9 < x) (hb : x < (-253/32)) : F x < 0 := by
  have hL : 0 < x - -9 := sub_pos.mpr ha
  have hR : 0 < (-253/32)-x := sub_pos.mpr hb
  have ident : 2251875390625*(-F x) = 127532019454203396096*(x - -9)^0*((-253/32)-x)^8 + 677255004124021260288*(x - -9)^1*((-253/32)-x)^7 + 1494611615579822358528*(x - -9)^2*((-253/32)-x)^6 + 1775833770443979882496*(x - -9)^3*((-253/32)-x)^5 + 1255479949610367057920*(x - -9)^4*((-253/32)-x)^4 + 591926101479834648576*(x - -9)^5*((-253/32)-x)^3 + 233613095285284420608*(x - -9)^6*((-253/32)-x)^2 + 81337083142886212608*(x - -9)^7*((-253/32)-x)^1 + 15115308535424848941*(x - -9)^8*((-253/32)-x)^0 := by unfold F; ring
  have pos : 0 < 2251875390625*(-F x) := by rw [ident]; positivity
  linarith only [pos]

private theorem sign2 (x : ℝ) (ha : (-253/32) < x) (hb : x < (-109/16)) : F x < 0 := by
  have hL : 0 < x - (-253/32) := sub_pos.mpr ha
  have hR : 0 < (-109/16)-x := sub_pos.mpr hb
  have ident : 2251875390625*(-F x) = 15115308535424848941*(x - (-253/32))^0*((-109/16)-x)^8 + 160507853423911370448*(x - (-253/32))^1*((-109/16)-x)^7 + 787808487252460525488*(x - (-253/32))^2*((-109/16)-x)^6 + 2150774281811468865216*(x - (-253/32))^3*((-109/16)-x)^5 + 3507766931596777092320*(x - (-253/32))^4*((-109/16)-x)^4 + 3506923348356128176896*(x - (-253/32))^5*((-109/16)-x)^3 + 2112295557108035943168*(x - (-253/32))^6*((-109/16)-x)^2 + 705233469049114375168*(x - (-253/32))^7*((-109/16)-x)^1 + 100452697422304455936*(x - (-253/32))^8*((-109/16)-x)^0 := by unfold F; ring
  have pos : 0 < 2251875390625*(-F x) := by rw [ident]; positivity
  linarith only [pos]

private theorem sign3 (x : ℝ) (ha : (-109/16) < x) (hb : x < (-37/8)) : F x < 0 := by
  have hL : 0 < x - (-109/16) := sub_pos.mpr ha
  have hR : 0 < (-37/8)-x := sub_pos.mpr hb
  have ident : 2251875390625*(-F x) = 392393349305876781*(x - (-109/16))^0*((-37/8)-x)^8 + 3907803906394836688*(x - (-109/16))^1*((-37/8)-x)^7 + 16185376089023683248*(x - (-109/16))^2*((-37/8)-x)^6 + 36469220808158851776*(x - (-109/16))^3*((-37/8)-x)^5 + 49252374307783428320*(x - (-109/16))^4*((-37/8)-x)^4 + 41119544530469051136*(x - (-109/16))^5*((-37/8)-x)^3 + 20847768307441060608*(x - (-109/16))^6*((-37/8)-x)^2 + 5896021665600304128*(x - (-109/16))^7*((-37/8)-x)^1 + 714708131449072896*(x - (-109/16))^8*((-37/8)-x)^0 := by unfold F; ring
  have pos : 0 < 2251875390625*(-F x) := by rw [ident]; positivity
  linarith only [pos]

private theorem sign4 (x : ℝ) (ha : (-37/8) < x) (hb : x < (-1/4)) : F x < 0 := by
  have hL : 0 < x - (-37/8) := sub_pos.mpr ha
  have hR : 0 < (-1/4)-x := sub_pos.mpr hb
  have ident : 2251875390625*(-F x) = 2791828638472941*(x - (-37/8))^0*((-1/4)-x)^8 + 20941218060848208*(x - (-37/8))^1*((-1/4)-x)^7 + 61971142186397808*(x - (-37/8))^2*((-1/4)-x)^6 + 93849480648778176*(x - (-37/8))^3*((-1/4)-x)^5 + 79694096164413920*(x - (-37/8))^4*((-1/4)-x)^4 + 38490985053002496*(x - (-37/8))^5*((-1/4)-x)^3 + 9933309550096128*(x - (-37/8))^6*((-1/4)-x)^2 + 1087432655807488*(x - (-37/8))^7*((-1/4)-x)^1 + 8014259133696*(x - (-37/8))^8*((-1/4)-x)^0 := by unfold F; ring
  have pos : 0 < 2251875390625*(-F x) := by rw [ident]; positivity
  linarith only [pos]

private theorem sign5 (x : ℝ) (ha : (-1/4) < x) (hb : x < (-1/5)) : 0 < slope x := by
  have hL : 0 < x - (-1/4) := sub_pos.mpr ha
  have hR : 0 < (-1/5)-x := sub_pos.mpr hb
  have ident : 1*slope x = 17845259883125000*(x - (-1/4))^0*((-1/5)-x)^7 + 123902118841000000*(x - (-1/4))^1*((-1/5)-x)^6 + 368670991025700000*(x - (-1/4))^2*((-1/5)-x)^5 + 609407399652640000*(x - (-1/4))^3*((-1/5)-x)^4 + 604377967669760000*(x - (-1/4))^4*((-1/5)-x)^3 + 359618090279731200*(x - (-1/4))^5*((-1/5)-x)^2 + 118872814896414720*(x - (-1/4))^6*((-1/5)-x)^1 + 16839424701628416*(x - (-1/4))^7*((-1/5)-x)^0 := by unfold slope; ring
  have pos : 0 < 1*slope x := by rw [ident]; positivity
  linarith only [pos]

private theorem sign6 (x : ℝ) (ha : (-1/5) < x) (hb : x < (5/2)) : 0 < F x := by
  have hL : 0 < x - (-1/5) := sub_pos.mpr ha
  have hR : 0 < (5/2)-x := sub_pos.mpr hb
  have ident : 3486784401*F x = 246530916352*(x - (-1/5))^0*((5/2)-x)^8 + 45824915824640*(x - (-1/5))^1*((5/2)-x)^7 + 243781093043200*(x - (-1/5))^2*((5/2)-x)^6 + 537253134464000*(x - (-1/5))^3*((5/2)-x)^5 + 628962183160000*(x - (-1/5))^4*((5/2)-x)^4 + 421785328700000*(x - (-1/5))^5*((5/2)-x)^3 + 162608536562500*(x - (-1/5))^6*((5/2)-x)^2 + 33758320625000*(x - (-1/5))^7*((5/2)-x)^1 + 2978027734375*(x - (-1/5))^8*((5/2)-x)^0 := by unfold F; ring
  have pos : 0 < 3486784401*F x := by rw [ident]; positivity
  linarith only [pos]

private theorem sign7 (x : ℝ) (ha : (5/2) < x) (hb : x < (26/5)) : 0 < F x := by
  have hL : 0 < x - (5/2) := sub_pos.mpr ha
  have hR : 0 < (26/5)-x := sub_pos.mpr hb
  have ident : 3486784401*F x = 2978027734375*(x - (5/2))^0*((26/5)-x)^8 + 13890123125000*(x - (5/2))^1*((26/5)-x)^7 + 23531154062500*(x - (5/2))^2*((26/5)-x)^6 + 27974602550000*(x - (5/2))^3*((26/5)-x)^5 + 50682377410000*(x - (5/2))^4*((26/5)-x)^4 + 72363182816000*(x - (5/2))^5*((26/5)-x)^3 + 49611401099200*(x - (5/2))^6*((26/5)-x)^2 + 12837187900160*(x - (5/2))^7*((26/5)-x)^1 + 216807887872*(x - (5/2))^8*((26/5)-x)^0 := by unfold F; ring
  have pos : 0 < 3486784401*F x := by rw [ident]; positivity
  linarith only [pos]

private theorem sign8 (x : ℝ) (ha : (26/5) < x) (hb : x < (21/4)) : slope x < 0 := by
  have hL : 0 < x - (26/5) := sub_pos.mpr ha
  have hR : 0 < (21/4)-x := sub_pos.mpr hb
  have ident : 1*(-slope x) = 4263446322118656*(x - (26/5))^0*((21/4)-x)^7 + 30330215537909760*(x - (26/5))^1*((21/4)-x)^6 + 92461615566336000*(x - (26/5))^2*((21/4)-x)^5 + 156575476645760000*(x - (26/5))^3*((21/4)-x)^4 + 159069439005840000*(x - (26/5))^4*((21/4)-x)^3 + 96950752498500000*(x - (26/5))^5*((21/4)-x)^2 + 32824185703500000*(x - (26/5))^6*((21/4)-x)^1 + 4762241915625000*(x - (26/5))^7*((21/4)-x)^0 := by unfold slope; ring
  have pos : 0 < 1*(-slope x) := by rw [ident]; positivity
  linarith only [pos]

private theorem sign9 (x : ℝ) (ha : (21/4) < x) (hb : x < 14) : F x < 0 := by
  have hL : 0 < x - (21/4) := sub_pos.mpr ha
  have hR : 0 < 14-x := sub_pos.mpr hb
  have ident : 450375078125*(-F x) = 7678809*(x - (21/4))^0*(14-x)^8 + 426758306112*(x - (21/4))^1*(14-x)^7 + 6997313550192*(x - (21/4))^2*(14-x)^6 + 44655580031104*(x - (21/4))^3*(14-x)^5 + 133852173351680*(x - (21/4))^4*(14-x)^4 + 190068963323904*(x - (21/4))^5*(14-x)^3 + 109144163028992*(x - (21/4))^6*(14-x)^2 + 11253180301312*(x - (21/4))^7*(14-x)^1 + 2265700368384*(x - (21/4))^8*(14-x)^0 := by unfold F; ring
  have pos : 0 < 450375078125*(-F x) := by rw [ident]; positivity
  linarith only [pos]

private theorem sign10 (x : ℝ) (ha : 14 < x) : F x < 0 := by
  have hL : 0 < x - 14 := sub_pos.mpr ha
  have ident : 1*(-F x) = 172859220*1 + 59922770*(x-14)^1 + 93482453*(x-14)^2 + 40469940*(x-14)^3 + 7619319*(x-14)^4 + 752610*(x-14)^5 + 40755*(x-14)^6 + 1144*(x-14)^7 + 13*(x-14)^8 := by unfold F; ring
  have pos : 0 < 1*(-F x) := by rw [ident]; positivity
  linarith only [pos]

private theorem root_location (x : ℝ) (h : F x=0) :
    x ∈ Set.Ioo (-1/4) (-1/5) ∨ x ∈ Set.Ioo (26/5) (21/4) := by
  rcases lt_trichotomy x (-9:ℝ) with y | y | h0
  · have v := sign0 x y
    rw [h] at v; exact (lt_irrefl _ v).elim
  · rw [y] at h; norm_num [F] at h
  rcases lt_trichotomy x ((-253/32):ℝ) with y | y | h1
  · have v := sign1 x h0 y
    rw [h] at v; exact (lt_irrefl _ v).elim
  · rw [y] at h; norm_num [F] at h
  rcases lt_trichotomy x ((-109/16):ℝ) with y | y | h2
  · have v := sign2 x h1 y
    rw [h] at v; exact (lt_irrefl _ v).elim
  · rw [y] at h; norm_num [F] at h
  rcases lt_trichotomy x ((-37/8):ℝ) with y | y | h3
  · have v := sign3 x h2 y
    rw [h] at v; exact (lt_irrefl _ v).elim
  · rw [y] at h; norm_num [F] at h
  rcases lt_trichotomy x ((-1/4):ℝ) with y | y | h4
  · have v := sign4 x h3 y
    rw [h] at v; exact (lt_irrefl _ v).elim
  · rw [y] at h; norm_num [F] at h
  rcases lt_trichotomy x ((-1/5):ℝ) with y | y | h5
  · left; exact ⟨h4,y⟩
  · rw [y] at h; norm_num [F] at h
  rcases lt_trichotomy x ((5/2):ℝ) with y | y | h6
  · have v := sign6 x h5 y
    rw [h] at v; exact (lt_irrefl _ v).elim
  · rw [y] at h; norm_num [F] at h
  rcases lt_trichotomy x ((26/5):ℝ) with y | y | h7
  · have v := sign7 x h6 y
    rw [h] at v; exact (lt_irrefl _ v).elim
  · rw [y] at h; norm_num [F] at h
  rcases lt_trichotomy x ((21/4):ℝ) with y | y | h8
  · right; exact ⟨h7,y⟩
  · rw [y] at h; norm_num [F] at h
  rcases lt_trichotomy x (14:ℝ) with y | y | h9
  · have v := sign9 x h8 y
    rw [h] at v; exact (lt_irrefl _ v).elim
  · rw [y] at h; norm_num [F] at h
  have v := sign10 x h9
  rw [h] at v; exact (lt_irrefl _ v).elim

/-- The integral two-pair witness attains the lower bound of two real energies. -/
theorem exactlyTwoReal : ∃ r : Fin 2 → ℝ, Function.Injective r ∧
    ∀ e : ℝ, F e=0 ↔ ∃ i, e=r i := by
  obtain ⟨u,hu,Fu⟩ := intermediate_value_Ioo (a:=(-1/4:ℝ)) (b:=(-1/5:ℝ))
    (by norm_num) Fcont.continuousOn (show 0∈Set.Ioo (F (-1/4:ℝ)) (F (-1/5:ℝ)) by
      constructor <;> norm_num [F])
  obtain ⟨v,hv,Fv⟩ := intermediate_value_Ioo' (a:=(26/5:ℝ)) (b:=(21/4:ℝ))
    (by norm_num) Fcont.continuousOn (show 0∈Set.Ioo (F (21/4:ℝ)) (F (26/5:ℝ)) by
      constructor <;> norm_num [F])
  have inc : StrictMonoOn (F (K:=ℝ)) (Set.Ioo (-1/4) (-1/5)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) Fcont.continuousOn fun x hx => by
      have hh := interior_subset hx
      rw [Fslope]; exact sign5 _ hh.1 hh.2
  have dec : StrictAntiOn (F (K:=ℝ)) (Set.Ioo (26/5) (21/4)) :=
    strictAntiOn_of_deriv_neg (convex_Ioo _ _) Fcont.continuousOn fun x hx => by
      have hh := interior_subset hx
      rw [Fslope]; exact sign8 _ hh.1 hh.2
  have sep : u ≠ v := ne_of_lt (lt_trans hu.2 (lt_trans (by norm_num : (-1/5:ℝ)<26/5) hv.1))
  refine ⟨![u,v], ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.cons_val]
  · intro e
    constructor
    · intro he
      obtain h | h := root_location e he
      · exact ⟨0,inc.injOn h hu (he.trans Fu.symm)⟩
      · exact ⟨1,dec.injOn h hv (he.trans Fv.symm)⟩
    · rintro ⟨i,rfl⟩
      fin_cases i <;> first | exact Fu | exact Fv

#print axioms exactlyTwoReal
end
end PhysicalCCD
