import OeisProofs.A099733.Data

/-! Kernel checks (split into several modules to bound memory). -/

namespace OeisA099733

open Life OeisA099733.Fast

theorem chk21 : CHK 21 = true := by decide +kernel
theorem chk22 : CHK 22 = true := by decide +kernel
theorem chk23 : CHK 23 = true := by decide +kernel
theorem chk24 : CHK 24 = true := by decide +kernel
theorem chk25 : CHK 25 = true := by decide +kernel
theorem chk26 : CHK 26 = true := by decide +kernel
theorem chk28 : CHK 28 = true := by decide +kernel

end OeisA099733
