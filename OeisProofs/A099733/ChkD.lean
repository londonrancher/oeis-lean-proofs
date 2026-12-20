import OeisProofs.A099733.Data

/-! Kernel checks (split into several modules to bound memory). -/

namespace OeisA099733

open Life OeisA099733.Fast

theorem chk29 : CHK 29 = true := by decide +kernel

end OeisA099733
