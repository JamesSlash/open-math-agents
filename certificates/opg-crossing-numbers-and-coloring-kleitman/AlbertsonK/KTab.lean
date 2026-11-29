/-
# Finite tables for Kleitman's K_{5,n} argument (all checked by `decide +kernel`)

A white vertex's rotation (cyclic order of the 5 black vertices) is an index `r : Fin 24`;
`ovs[r]` is its orientation bitmask over the 10 black triples `i<j<k` (lexicographic).
Parity vectors over the 10 black pairs are bitmasks `p < 1024`. `lawE (E r s) p` is the
K_{2,3} parity law for a white pair with rotations `r, s`; `Dt r s` is the minimal weight of
a solution (Woodall's antidistance in the cyclic-order graph).
-/
import Mathlib

namespace AlbertsonK.KTab

def tm : List ℕ := [19, 37, 73, 134, 266, 524, 176, 336, 608, 896]

def ovs : List ℕ := [1023, 223, 439, 807, 591, 7, 830, 30, 636, 1016, 410, 216, 245, 613, 52, 432, 993, 800, 971, 387, 778, 584, 193, 0]

def Elist : List ℕ := [0, 7, 25, 30, 42, 45, 51, 52, 193, 198, 216, 223, 235, 236, 242, 245, 322, 325, 347, 348, 360, 367, 369, 374, 387, 388, 410, 413, 425, 430, 432, 439, 584, 591, 593, 598, 610, 613, 635, 636, 649, 654, 656, 663, 675, 676, 698, 701, 778, 781, 787, 788, 800, 807, 825, 830, 971, 972, 978, 981, 993, 998, 1016, 1023]

/-- `(e, minimal weight, solutions of weight ≤ 2)`. -/
def etab : List (ℕ × ℕ × List ℕ) := [(0, 4, []), (7, 3, []), (25, 3, []), (30, 2, [528]), (42, 3, []), (45, 2, [288]), (51, 2, [192]), (52, 3, []), (193, 3, []), (198, 2, [514]), (216, 2, [513]), (223, 1, [512]), (235, 2, [320, 520]), (236, 3, []), (242, 3, []), (245, 2, [160, 516]), (322, 3, []), (325, 2, [260]), (347, 2, [264, 576]), (348, 3, []), (360, 2, [257]), (367, 1, [256]), (369, 3, []), (374, 2, [144, 258]), (387, 2, [136]), (388, 3, []), (410, 3, []), (413, 2, [132, 544]), (425, 3, []), (430, 2, [130, 272]), (432, 2, [129]), (439, 1, [128]), (584, 3, []), (591, 2, [72, 768]), (593, 2, [68]), (598, 3, []), (610, 2, [66]), (613, 3, []), (635, 1, [64]), (636, 2, [48, 65]), (649, 2, [40]), (654, 3, []), (656, 3, []), (663, 2, [36, 640]), (675, 3, []), (676, 2, [34]), (698, 2, [33, 80]), (701, 1, [32]), (778, 2, [24]), (781, 3, []), (787, 3, []), (788, 2, [20]), (800, 3, []), (807, 2, [18, 384]), (825, 2, [17, 96]), (830, 1, [16]), (971, 1, [8]), (972, 2, [6, 9]), (978, 2, [5, 10]), (981, 1, [4]), (993, 2, [3, 12]), (998, 1, [2]), (1016, 1, [1]), (1023, 0, [0])]

def tpairs : List (ℕ × ℕ × ℕ) := [(0,1,4),(0,2,5),(0,3,6),(1,2,7),(1,3,8),(2,3,9),(4,5,7),(4,6,8),(5,6,9),(7,8,9)]

def sgl : List Bool := [false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false]

def bit (p k : ℕ) : Bool := p.testBit k

def wt (p : ℕ) : ℕ := ((List.range 10).map (fun k => if bit p k then 1 else 0)).sum

/-- Parity law: for every black triple `t`, the three pair bits of `p` sum to `1 + e_t`. -/
def lawE (e p : ℕ) : Bool :=
  (List.range 10).all fun t =>
    let q := tpairs.getD t (0, 0, 0)
    (bit p q.1 ^^ bit p q.2.1 ^^ bit p q.2.2) == !(bit e t)

def ov (r : Fin 24) : ℕ := ovs.getD r.1 0

def E (r s : Fin 24) : ℕ := ov r ^^^ ov s

def look (e : ℕ) : ℕ × List ℕ := ((etab.find? (·.1 == e)).map (·.2)).getD (0, [])

def mw (e : ℕ) : ℕ := (look e).1

def solE (e : ℕ) : List ℕ := (look e).2

def Dt (r s : Fin 24) : ℕ := mw (E r s)

def sg (r : Fin 24) : Bool := sgl.getD r.1 false

set_option maxRecDepth 100000

theorem E_mem_b : ((List.finRange 24).all fun r => (List.finRange 24).all fun s =>
    Elist.contains (E r s)) = true := by decide +kernel

theorem E_mem (r s : Fin 24) : E r s ∈ Elist := by
  have := E_mem_b
  simp only [List.all_eq_true, List.mem_finRange, true_implies, List.contains_iff_mem] at this
  exact this r s

theorem sols_b : (Elist.all fun e => (List.range 1024).all fun p =>
    !lawE e p || (decide (mw e ≤ wt p) && decide (wt p % 2 = mw e % 2) &&
      (!decide (wt p ≤ 2) || (solE e).contains p))) = true := by decide +kernel

theorem sols (e p : ℕ) (he : e ∈ Elist) (hp : p < 1024) (h : lawE e p = true) :
    mw e ≤ wt p ∧ wt p % 2 = mw e % 2 ∧ (wt p ≤ 2 → p ∈ solE e) := by
  have := sols_b
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at this
  rcases this e he p hp with h' | ⟨⟨h1, h2⟩, h3⟩
  · rw [h] at h'; exact absurd h' (by decide)
  · refine ⟨h1, h2, fun hw => ?_⟩
    rcases h3 with h3 | h3
    · exact absurd hw (by simpa using h3)
    · exact h3

end AlbertsonK.KTab
