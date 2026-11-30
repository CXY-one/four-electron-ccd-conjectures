"""Generate concrete rational two-sided rank certificates for OrbitRanks.lean.

The source matrices are wedge and Lie-action matrices computed from normal
forms in Lean. The generator finds CUR witnesses, but Lean checks their
products before the Matrix.rank bounds are used.
"""
import itertools
from pathlib import Path

import sympy as sp

from flattenings import FORMS, wedge_sign


def input_matrix(form, tangent):
    triples = list(itertools.combinations(range(7), 3))
    terms = [tuple(int(x) - 1 for x in t) for t in form.split()]
    pairs = list(itertools.combinations(range(7), 2))
    if not tangent:
        return sp.Matrix([[sum(wedge_sign(t + a + b) for t in terms) for b in pairs] for a in pairs])
    mat = sp.zeros(35, 49)
    for t in terms:
        for j in t:
            for i in range(7):
                new = tuple(i if k == j else k for k in t)
                if wedge_sign(new):
                    mat[triples.index(tuple(sorted(new))), 7 * j + i] += wedge_sign(new)
    return mat


def lean_list(values):
    return '[' + ', '.join(map(str, values)) + ']'


def matrix_def(name, a):
    return f"private def {name} : Matrix (Fin {a.rows}) (Fin {a.cols}) ℚ :=\n  readRat " + lean_list([lean_list(a.row(i)) for i in range(a.rows)]) + '\n'


SKELETON = '''import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic.NormNum

namespace CCDOrbitRanks

set_option maxHeartbeats 0
set_option maxRecDepth 200000

private def readRat {a b : Nat} (data : List (List ℚ)) : Matrix (Fin a) (Fin b) ℚ :=
  fun i j => (data[i.val]!).getD j.val 0

def wedgeSign : List Nat → Int
  | [] => 1
  | a :: t => if a ∈ t then 0 else (-1 : Int) ^ (t.filter (· < a)).length * wedgeSign t

private def eps (p : List Nat) (t : List Nat) : Int :=
  if p.length = t.length && p.all (fun k => t.contains k) then wedgeSign t else 0

def flatten (tau : List (List Nat)) : Matrix (Fin 21) (Fin 21) ℚ :=
  fun i j => ((tau.map (fun t => wedgeSign (t ++ pairs[i.val]! ++ pairs[j.val]!))).sum : Int)

private def tangent (tau : List (List Nat)) : Matrix (Fin 35) (Fin 49) ℚ :=
  fun row col => ((tau.map fun t =>
    if col.val / 7 ∈ t then
      eps triples[row.val]! (t.map (fun k => if k == col.val / 7 then col.val % 7 else k))
    else 0).sum : Int)

private theorem split_rank {K : Type*} [Field K] {m n r : Nat}
    (T : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin m) (Fin r) K)
    (B : Matrix (Fin r) (Fin n) K) (I : Matrix (Fin r) (Fin m) K)
    (J : Matrix (Fin n) (Fin r) K) (hT : T = C * B) (hC : I * C = 1)
    (hB : B * J = 1) : T.rank = r := by
  apply le_antisymm
  · rw [hT]
    exact (Matrix.rank_mul_le_left _ _).trans C.rank_le_width
  · have h : I * T * J = 1 := by rw [hT, ← Matrix.mul_assoc I, hC, Matrix.one_mul, hB]
    have lower := (Matrix.rank_mul_le_left (I * T) J).trans (Matrix.rank_mul_le_right I T)
    simpa [h] using lower
'''


def generate():
    src = SKELETON
    basis = []
    for size, name in [(2, 'pairs'), (3, 'triples')]:
        basis.append(f"def {name} : List (List Nat) := " + lean_list([lean_list(i) for i in itertools.combinations(range(7), size)]))
    src = src.replace('def flatten', '\n'.join(basis) + '\n\ndef flatten')
    for index, text in enumerate(FORMS[1:], 2):
        src += f"\ndef orbit{index} : List (List Nat) := " + lean_list([lean_list(int(k) - 1 for k in s) for s in text.split()]) + '\n'
        for tangent, label in [(False, 'flatten'), (True, 'tangent')]:
            mat = input_matrix(text, tangent)
            _, cols = mat.rref()
            c = mat[:, list(cols)]
            _, rows = c.T.rref()
            inv = c[list(rows), :].inv()
            i = sp.zeros(len(cols), mat.rows)
            j = sp.zeros(mat.cols, len(cols))
            for h, x in enumerate(rows):
                i[:, x] = inv[:, h]
            for h, x in enumerate(cols):
                j[x, h] = 1
            b = i * mat
            assert mat == c * b and i * c == sp.eye(len(cols)) and b * j == sp.eye(len(cols))
            prefix = f'{label}{index}'
            for suffix, a in [('C', c), ('B', b), ('I', i), ('J', j)]:
                src += matrix_def(prefix + suffix, a)
            src += f'''private theorem {prefix}_factorization :
    {label} orbit{index} = {prefix}C * {prefix}B ∧
    {prefix}I * {prefix}C = 1 ∧ {prefix}B * {prefix}J = 1 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    ext i j
    revert i j
    decide +kernel

theorem {prefix}_rank : ({label} orbit{index}).rank = {len(cols)} :=
  split_rank _ {prefix}C {prefix}B {prefix}I {prefix}J {prefix}_factorization.1
    {prefix}_factorization.2.1 {prefix}_factorization.2.2

/-- The rational splitting identities also certify the rank after scalar extension. -/
theorem {prefix}_rank_map {{K : Type*}} [Field K] (f : ℚ →+* K) :
    (({label} orbit{index}).map f).rank = {len(cols)} := by
  apply split_rank _ ({prefix}C.map f) ({prefix}B.map f) ({prefix}I.map f) ({prefix}J.map f)
  · rw [← Matrix.map_mul, {prefix}_factorization.1]
  · rw [← Matrix.map_mul, {prefix}_factorization.2.1, Matrix.map_one f f.map_zero f.map_one]
  · rw [← Matrix.map_mul, {prefix}_factorization.2.2, Matrix.map_one f f.map_zero f.map_one]
#print axioms {prefix}_rank
#print axioms {prefix}_rank_map
'''
    src += '\nend CCDOrbitRanks\n'
    dest = Path(__file__).resolve().parents[1] / 'lean' / 'OrbitRanks.lean'
    dest.write_text(src, encoding='utf8')


if __name__ == '__main__':
    generate()

