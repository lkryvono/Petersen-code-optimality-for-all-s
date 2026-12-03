import RieszProof.CellCertData

/-! Exact cell margins and window arithmetic in Blueprint C1, C8, C9 and C10.
All row arithmetic is rational. `windowArithmetic` checks the completed-square
balance and the payment for the seventh-power term. The pointwise lower bounds
for the entries in `Window.lower` are separate polynomial inequalities. -/

namespace Riesz10S3.CellCert

def margin (c : Cell) : Rat := (counts c).orderedTripleSum / (6 * 2 ^ 40 : Rat) - 45 / 2

def noncore : List Cell := allCells.filter fun c => c != .P && c != .Q
def nonslab : List Cell := noncore.filter fun c => c != .S0 && c != .S1 && c != .S2

/-- The fourteen lower-band rows in harmonic_cells_next_prices.json. -/
def lowerFixed : List Cell :=
  [.EC5P3P2, .EP2, .EP2P2, .EP2P2P2, .EP2P2P2P2, .EP2P2P2P2P2, .EP3P2P2,
   .EP3P3P2P2, .EP4P3, .EP5, .EP5P2P2, .EP5P3, .EP5P3P2, .S2]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cell_counts :
    allCells.Nodup ∧ allCells.length = 82 ∧ noncore.length = 80 ∧ nonslab.length = 77 := by
  decide +kernel

theorem margin_minima :
    noncore.all (fun c => decide (10013889 / 34359738368 ≤ margin c)) = true ∧
    nonslab.all (fun c => decide (62214615 / 137438953472 ≤ margin c)) = true ∧
    margin .S2 = 10013889 / 34359738368 ∧ margin .EP2P2P2P2P2 = 62214615 / 137438953472 ∧
    margin .S0 = 1686695499 / 137438953472 ∧ margin .S1 = 641863557 / 137438953472 := by
  decide +kernel

theorem lower_band_inventory :
    lowerFixed.Nodup ∧ lowerFixed.length = 14 ∧
    (noncore.filter fun c => decide (639 / 377090 < margin c)).length = 65 ∧
    noncore.all (fun c => (decide (margin c ≤ 639 / 377090)) ==
      (lowerFixed.contains c || c == .EP5P2)) = true := by
  decide +kernel

def reserve : Cell → Rat
  | .S2 => 94 / 100000
  | .EP3P2P2 => 15 / 10000
  | _ => 0

/-- Completed-square aggregate (B), using denominators from the price files. -/
def balance (c : Cell) (w : Window) : Rat :=
  w.fraction * (margin c + reserve c) +
    ((counts c).pairCounts.zip w.lower).foldl
      (fun s (n, b) => s + (n : Rat) * ((b : Rat) / 10 ^ 10)) 0 -
    w.columns.foldl (fun s col =>
      s + (((counts c).vertexCounts[col.rootClass]?.getD 0 : Nat) : Rat) *
        (((col.weight : Rat) / 10 ^ 7) ^ 2) / (4 * w.fraction)) 0

def windowArithmetic (c : Cell) (w : Window) : Bool :=
  decide (0 < w.lo ∧ w.lo < w.hi ∧ 0 < w.fraction ∧ w.fraction ≤ 1) &&
  decide ((w.seventh : Rat) * 300000 / 10 ^ 12 ≤
    min 1 (7 * (if w.scaled then w.hi else w.lo) / 5)) &&
  decide (w.moments.length = 4 ∧ w.lower.length = (counts c).pairCounts.length) &&
  w.columns.all (fun col => decide (col.rootClass < (counts c).vertexCounts.length)) &&
  decide (0 < balance c w)

def contiguous (start finish : Rat) : List Window → Bool
  | [] => decide (start = finish)
  | w :: ws => decide (w.lo = start ∧ w.lo < w.hi) && contiguous w.hi finish ws

def start (c : Cell) : Rat :=
  if c = .S2 then 14 / 100 else if c = .EP5P2 then 10 / 100 else 18 / 100

def windowCells : List Cell := ordinaryWindowCells ++ [.EP5P2, .EP3P2P2, .S2]

theorem window_inventory :
    windowCells.Nodup ∧ ordinaryWindowCells.length = 28 ∧
    (ordinaryWindowCells.map (fun c => (windows c).length)).sum = 126 ∧
    (windows .EP5P2).length = 7 ∧ (windows .EP3P2P2).length = 4 ∧
    (windows .S2).length = 5 ∧
    windowCells.all (fun c => contiguous (start c) (17 / 10) (windows c)) = true := by
  decide +kernel

theorem all_window_balances :
    windowCells.all (fun c => (windows c).all (windowArithmetic c)) = true := by
  decide +kernel

theorem first_EP3P2P2_balance :
    ((windows .EP3P2P2).head?.map (balance .EP3P2P2)) =
      some (1079212292288641 / 10737418240000000000) := by
  decide +kernel

theorem slab_debits :
    (152 / 100000 : Rat) * (7964 / 1000) < margin .S0 ∧
    (466 / 100000 : Rat) < margin .S1 ∧
    (-857 / 1000000 : Rat) + 16 * (2478 / 10000000) - 28 * (1099 / 10000000)
      = 306 / 10000000 ∧
    (4 / 1000 : Rat) * (7964 / 1000) < 33 / 1000 ∧
    (152 / 100000 : Rat) * (7964 / 1000) < 122 / 10000 := by
  decide +kernel

end Riesz10S3.CellCert
