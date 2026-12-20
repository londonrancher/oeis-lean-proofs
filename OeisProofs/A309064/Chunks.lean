import OeisProofs.A309064.Checkpoints

/-!
# A309064: certifying the checkpoints (`decide +kernel`, no `native_decide`)
-/

namespace OeisA309064

open Tiling

theorem chunk1 : go B1 tr 20000 e0 = some E1 := by decide +kernel
theorem chunk2 : go B1 tr 20000 E1 = some E2 := by decide +kernel
theorem chunk3 : go B1 tr 20000 E2 = some E3 := by decide +kernel
theorem chunk4 : go B1 tr 20000 E3 = some E4 := by decide +kernel
theorem chunk5 : go B1 tr 16420 E4 = some E5 := by decide +kernel

end OeisA309064
