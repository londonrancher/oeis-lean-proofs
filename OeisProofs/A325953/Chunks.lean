import OeisProofs.A325953.Checkpoints

/-!
# A325953: certifying the checkpoints

Each `chunkK` runs the fast model in the kernel (`decide +kernel`, no `native_decide`) from one
checkpoint to the next. The run is split into twelve declarations only to bound the kernel's
memory use.
-/

namespace OeisA325953

open Langton3

theorem chunk1 : go3 B3 7800 e0 = some E1 := by decide +kernel
theorem chunk2 : go3 B3 7800 E1 = some E2 := by decide +kernel
theorem chunk3 : go3 B3 7800 E2 = some E3 := by decide +kernel
theorem chunk4 : go3 B3 7800 E3 = some E4 := by decide +kernel
theorem chunk5 : go3 B3 7800 E4 = some E5 := by decide +kernel
theorem chunk6 : go3 B3 7800 E5 = some E6 := by decide +kernel
theorem chunk7 : go3 B3 7800 E6 = some E7 := by decide +kernel
theorem chunk8 : go3 B3 7800 E7 = some E8 := by decide +kernel
theorem chunk9 : go3 B3 7800 E8 = some E9 := by decide +kernel
theorem chunk10 : go3 B3 7800 E9 = some E10 := by decide +kernel
theorem chunk11 : go3 B3 7800 E10 = some E11 := by decide +kernel
theorem chunk12 : go3 B3 7675 E11 = some E12 := by decide +kernel

end OeisA325953
