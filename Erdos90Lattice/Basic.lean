module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sym

/-!
# Unit distances

The definition and notation used by the advertised statement in `Challenge.lean`, repeated here
so that the proof development can use them. They agree verbatim with the ones in
`Challenge.lean` (Comparator checks the definition) and with `unitDistNum` of
`FormalConjecturesForMathlib/Geometry/Metric.lean` and `ℝ²` of
`FormalConjecturesForMathlib/Geometry/2d.lean` in google-deepmind/formal-conjectures.
-/

@[expose] public section

open scoped Finset

/-- The plane `ℝ²` (notation of formal-conjectures, `FormalConjecturesForMathlib/Geometry/2d.lean`). -/
scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {X : Type*} [MetricSpace X]

/-- The number of pairs of points of a finite set `s` in a metric space that are distance 1 apart.
-/
noncomputable def unitDistNum (s : Finset X) : ℕ := #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

end
