# Sawin's lattice reduction for unit distances (Erdős Problem 90)

[![CI](https://github.com/nyapicom/erdos90-lattice-reduction/actions/workflows/ci.yml/badge.svg)](https://github.com/nyapicom/erdos90-lattice-reduction/actions/workflows/ci.yml)

A Lean 4 + Mathlib proof of Sawin's Lemma 2 (*An explicit lower bound for the unit distance
problem*, arXiv:2605.20579), the geometry-of-numbers step of his explicit disproof of the Erdős
unit distance conjecture. Let `d ≥ 1`, `R > 1`, let `Λ ⊆ ℝ^{2d}` be an additive subgroup whose
nonzero vectors have Euclidean norm at least `ρ > 0`, let `π : Λ → ℝ²` be an injective additive
map, and let `S ⊆ Λ` be a finite set with `‖v‖ ≤ 1` and `‖π v‖ = 1` for `v ∈ S`. Then some
nonempty finite `U ⊆ ℝ²` has

```text
#U ≤ (2R/ρ + 1)^{2d}   and   (1 − 1/R)^{2d} · #S · #U ≤ 2 · u(U),
```

where `u(U)` (`unitDistNum U`) is the number of unordered pairs of points of `U` at distance `1`.

| Lean | Statement | Source |
|---|---|---|
| `Erdos90Lattice.sawin_lattice_reduction` | the statement above | Sawin, Lemma 2 |

The statement is `Erdos90.sawin_lattice_reduction` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/90.lean),
with that repository's `unitDistNum` and notation `ℝ²` repeated in `Challenge.lean` so that the
statement depends on Mathlib only. `unitDistNum U` counts the elements `p` of `U.sym2` (unordered
pairs, including the diagonal) with `dist p.out.1 p.out.2 = 1`. The hypothesis `1 ≤ d` is part
of the statement but is not used by the proof.

## Files

- `Challenge.lean`: the definition, the notation and the statement, with `sorry`.
- `Solution.lean`: the same statement, proved.
- `Erdos90Lattice/Basic.lean`: the definition and notation, repeated for the proof development.
- `Erdos90Lattice/Lemmas.lean`: for separated sets in a finite-dimensional real inner product
  space, packing, averaging over centres and the good-centre argument
  (`exists_ballCount_shrink_ge` with `exists_uniform_ratio_lt` and `not_geometric_growth`), and
  ordered versus unordered pairs (namespace `Erdos90Lattice.Packing`).
- `Erdos90Lattice/Proof.lean`: ordered unit pairs are at most twice `unitDistNum`.
- `comparator.json`: the declarations that `lake comparator` checks between Challenge and Solution.
- `formalization.yaml`: provenance, sources, automation and fidelity notes.

## Proof outline

Work in a finite-dimensional real inner product space `E` of dimension `n` (here
`ℝ^{2d}`, `n = 2d`) with a set `L` whose distinct points are at distance at least `ρ` (here `Λ`).
Write `ballCount L t r` for the number of points of `L` in the closed ball `B(t, r)`.

1. **Packing (`card_le_of_separated_in_ball`, `finite_inter_closedBall_of_separated`,
   `ballCount_le`).** The open balls of radius `ρ/2` around the points of `L ∩ B(c, r)` are
   disjoint and lie in the open ball `B(c, r + ρ/2)`; comparing Haar measures
   (`μ B(x, s) = s^n μ B(0, 1)`) gives, for `r ≥ 0`, `#(L ∩ B(c, r)) ≤ (2r/ρ + 1)^n`. In particular
   `L ∩ B(c, r)` is finite.
2. **Averaging over centres (`lintegral_ballCount_ge`, `lintegral_ballCount_le`).** For a Haar
   measure `μ` and `T`,
   `ballCount L 0 (T − r) · μ B(0, r) ≤ ∫_{B(0,T)} ballCount L t r dμ(t) ≤ ballCount L 0 (T + r) · μ B(0, r)`,
   by writing the count as a sum of indicators of the closed balls `B(x, r)` over the finitely
   many `x ∈ L` with `‖x‖ ≤ T − r` (lower bound) or `‖x‖ ≤ T + r` (upper bound).
3. **A good centre (`exists_ballCount_shrink_ge`).** If `0 ∈ L` and `R > 1`, some `t` has
   `ballCount L t R ≥ 1` and `ballCount L t (R − 1) ≥ (1 − 1/R)^n · ballCount L t R`. Suppose
   not, and let `α = (1 − 1/R)^n`. The counts are integers bounded by step 1, so a single
   `β < α` gives `ballCount L t (R − 1) ≤ β · ballCount L t R` for every `t`
   (`exists_uniform_ratio_lt`; where `ballCount L t R = 0` both sides are `0`). Integrating over
   `t ∈ B(0, s + R − 1)` with step 2 gives
   `ballCount L 0 s ≤ (β/α) · ballCount L 0 (s + 2R − 1)` for all `s ≥ 0`. Since
   `ballCount L 0 0 ≥ 1`, the counts around `0` would grow geometrically, which contradicts the
   polynomial bound `(2s/ρ + 1)^n` of step 1 (`not_geometric_growth`).
4. **The statement (`sawin_lattice_reduction`).** Apply step 3 to `L = Λ` (separated by the
   minimum-norm hypothesis) and take `U = π(Λ ∩ B(t, R))`. As `π` is injective,
   `#U = ballCount Λ t R ≥ 1`, and step 1 gives `#U ≤ (2R/ρ + 1)^{2d}`. For `x ∈ Λ ∩ B(t, R − 1)`
   and `v ∈ S`, `x + v ∈ B(t, R)` and `dist (π x) (π (x + v)) = ‖π v‖ = 1`; the map
   `(x, v) ↦ (π x, π (x + v))` is injective, so
   `#S · ballCount Λ t (R − 1)` is at most the number of ordered pairs of `U` at distance `1`,
   which is at most `2 · unitDistNum U` (`card_filter_product_le_two_mul_card_sym2`,
   `card_ordered_unit_pairs_le`). With step 3,
   `(1 − 1/R)^{2d} · #S · #U ≤ #S · ballCount Λ t (R − 1) ≤ 2 · unitDistNum U`.

Relation to the paper: the set `U`, the packing bound and the pair count are the paper's. The
paper finds the centre by averaging over a fundamental domain of the lattice, where the expected
count in a ball of radius `r` is `r^{2d} vol(B(0, 1))/covol(Λ)`; this proof instead averages over
large Euclidean balls and argues by contradiction with geometric growth (step 3), which does not
use the covolume and also covers subgroups of lower rank. The paper allows any norm on `ℝ^{2d}`
and counts all short vectors; the formal statement (from formal-conjectures) uses the Euclidean
norm and any finite set `S` of such vectors. The proof was planned without reading the paper's
proof; the paper was read afterwards to write this comparison.

## Contributions and provenance

- **nyapicom** (human; author and maintainer) designed and directs Aquifer, the tool the agent
  used (a store of Lean-verified results for AI provers, with search, elaboration feedback and an
  axiom audit), and designed and directed the working method under which this proof was produced:
  the rule for choosing the target statement, the loop of planning, delegating sections to
  subagents and checking, and the verification and review steps before submission. nyapicom
  decided to submit this result. nyapicom did not plan the proof or write the Lean code.
- **Claude Opus 5.5** (Anthropic), as an agent in Claude Code using Aquifer, chose the target by
  that rule, planned the proof, wrote all Lean code and checked it.

See `formalization.yaml` for details. No human has reviewed the proof mathematically; Lean's
kernel checks it, and Comparator checks that the solution proves exactly the statement of
`Challenge.lean` with the standard axioms only.

## Building

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh   # Linux with bubblewrap
```

Lean `v4.36.0`, Mathlib `v4.36.0`. The layout and checks come from
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate). Submission form:
https://submit.palomar-registry.org/

## License

Apache-2.0 (see `LICENSE`).
