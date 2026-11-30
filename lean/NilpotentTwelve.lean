import NilpotentTwelveBlock1
import NilpotentTwelveBlock2
import NilpotentTwelveBlock3
import NilpotentTwelveBlock4
import NilpotentTwelveBlock5
import NilpotentTwelveBlock6

import Mathlib.Tactic.FinCases

namespace NilpotentTwelve
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def listedOrbit : Fin 94 → List (List Nat × Int) := ![orbit1, orbit2, orbit3, orbit4, orbit5, orbit6, orbit7, orbit8, orbit9, orbit10, orbit11, orbit12, orbit13, orbit14, orbit15, orbit16, orbit17, orbit18, orbit19, orbit20, orbit21, orbit22, orbit23, orbit24, orbit25, orbit26, orbit27, orbit28, orbit29, orbit30, orbit31, orbit32, orbit33, orbit34, orbit35, orbit36, orbit37, orbit38, orbit39, orbit40, orbit41, orbit42, orbit43, orbit44, orbit45, orbit46, orbit47, orbit48, orbit49, orbit50, orbit51, orbit52, orbit53, orbit54, orbit55, orbit56, orbit57, orbit58, orbit59, orbit60, orbit61, orbit62, orbit63, orbit64, orbit65, orbit66, orbit67, orbit68, orbit69, orbit70, orbit71, orbit72, orbit73, orbit74, orbit75, orbit76, orbit77, orbit78, orbit79, orbit80, orbit81, orbit82, orbit83, orbit84, orbit85, orbit86, orbit87, orbit88, orbit89, orbit90, orbit91, orbit92, orbit93, orbit94]
def listedRank : Fin 94 → ℕ := ![6, 10, 15, 14, 12, 12, 15, 14, 12, 16, 14, 15, 18, 14, 16, 21, 14, 18, 17, 16, 20, 22, 23, 24, 24, 24, 18, 20, 20, 23, 24, 22, 20, 19, 20, 18, 22, 20, 22, 24, 23, 22, 18, 18, 21, 20, 20, 21, 21, 18, 22, 24, 25, 22, 22, 20, 24, 20, 21, 21, 20, 22, 24, 23, 24, 26, 25, 25, 24, 24, 24, 20, 20, 20, 24, 24, 24, 24, 24, 23, 24, 23, 26, 26, 24, 26, 25, 26, 27, 19, 20, 18, 21, 19]
def tableOrbitDimension : Fin 94 → ℕ := ![17, 26, 27, 27, 32, 33, 35, 35, 33, 38, 38, 38, 41, 41, 41, 42, 42, 42, 42, 42, 50, 54, 51, 51, 57, 59, 42, 49, 49, 56, 56, 53, 50, 43, 43, 46, 52, 52, 55, 54, 54, 55, 45, 47, 50, 50, 50, 50, 52, 48, 56, 59, 59, 54, 54, 54, 54, 51, 51, 53, 53, 53, 57, 57, 60, 60, 60, 60, 60, 57, 57, 49, 48, 48, 58, 58, 58, 58, 59, 55, 55, 56, 62, 62, 56, 61, 61, 63, 63, 47, 47, 47, 48, 48]
def nullconeDimensionBound : Fin 29 → ℕ := ![0, 0, 0, 0, 0, 0, 17, 17, 17, 17, 26, 26, 33, 33, 42, 42, 42, 42, 48, 48, 54, 54, 56, 57, 60, 61, 63, 63, 63]

/-- The dimensions in this lookup are external orbit dimensions, checked independently
by FLINT from the infinitesimal action. All 94 pairing ranks entering the implication
are derived from the original exterior pairing in Lean. Index 0 is Oeding's orbit 1. -/
theorem allPairingRanks {K : Type*} [Field K] [CharZero K] (i : Fin 94) :
    ((flatten (listedOrbit i)).map (Int.castRingHom K)).rank = listedRank i := by
  fin_cases i
  · exact rank1
  · exact rank2
  · exact rank3
  · exact rank4
  · exact rank5
  · exact rank6
  · exact rank7
  · exact rank8
  · exact rank9
  · exact rank10
  · exact rank11
  · exact rank12
  · exact rank13
  · exact rank14
  · exact rank15
  · exact rank16
  · exact rank17
  · exact rank18
  · exact rank19
  · exact rank20
  · exact rank21
  · exact rank22
  · exact rank23
  · exact rank24
  · exact rank25
  · exact rank26
  · exact rank27
  · exact rank28
  · exact rank29
  · exact rank30
  · exact rank31
  · exact rank32
  · exact rank33
  · exact rank34
  · exact rank35
  · exact rank36
  · exact rank37
  · exact rank38
  · exact rank39
  · exact rank40
  · exact rank41
  · exact rank42
  · exact rank43
  · exact rank44
  · exact rank45
  · exact rank46
  · exact rank47
  · exact rank48
  · exact rank49
  · exact rank50
  · exact rank51
  · exact rank52
  · exact rank53
  · exact rank54
  · exact rank55
  · exact rank56
  · exact rank57
  · exact rank58
  · exact rank59
  · exact rank60
  · exact rank61
  · exact rank62
  · exact rank63
  · exact rank64
  · exact rank65
  · exact rank66
  · exact rank67
  · exact rank68
  · exact rank69
  · exact rank70
  · exact rank71
  · exact rank72
  · exact rank73
  · exact rank74
  · exact rank75
  · exact rank76
  · exact rank77
  · exact rank78
  · exact rank79
  · exact rank80
  · exact rank81
  · exact rank82
  · exact rank83
  · exact rank84
  · exact rank85
  · exact rank86
  · exact rank87
  · exact rank88
  · exact rank89
  · exact rank90
  · exact rank91
  · exact rank92
  · exact rank93
  · exact rank94
theorem table_rank_cutoff {K : Type*} [Field K] [CharZero K] (i : Fin 94) (r : Fin 29)
    (h : ((flatten (listedOrbit i)).map (Int.castRingHom K)).rank ≤ r.val) :
    tableOrbitDimension i ≤ nullconeDimensionBound r := by
  rw [allPairingRanks] at h
  have t : ∀ (x : Fin 94) (y : Fin 29), listedRank x ≤ y.val →
      tableOrbitDimension x ≤ nullconeDimensionBound y := by decide +kernel
  exact t i r h

#print axioms allPairingRanks
#print axioms table_rank_cutoff
end NilpotentTwelve
