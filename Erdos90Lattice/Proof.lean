module

public import Erdos90Lattice.Basic
public import Erdos90Lattice.Lemmas

/-!
# Ordered unit pairs

The ordered pairs at distance `1` in a finite set are at most twice `unitDistNum`.
-/

@[expose] public section

namespace Erdos90Lattice

open Erdos90Lattice.Packing

/-- Ordered pairs at distance `1` are at most twice the unordered ones (`unitDistNum`). -/
theorem card_ordered_unit_pairs_le {X : Type*} [MetricSpace X] (s : Finset X) :
    (Finset.filter (fun p : X × X => dist p.1 p.2 = 1) (s ×ˢ s)).card ≤ 2 * unitDistNum s := by
  classical
  unfold unitDistNum
  convert card_filter_product_le_two_mul_card_sym2 s (fun x y => dist x y = 1)
    (fun x y h => by rw [dist_comm]; exact h)

end Erdos90Lattice
