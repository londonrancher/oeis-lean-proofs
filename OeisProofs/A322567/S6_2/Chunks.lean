import OeisProofs.A322567.S6_2.Checkpoints

/-!
# A322567: certifying the checkpoints (`decide +kernel`, no `native_decide`)
-/

namespace OeisA322567.S6_2

open Tiling

theorem chunk1 : go B1 tr 3328 e0 = some E1 := by decide +kernel

end OeisA322567.S6_2
