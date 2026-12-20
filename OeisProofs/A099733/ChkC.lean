import OeisProofs.A099733.Data

/-! Kernel checks (split into several modules to bound memory). -/

namespace OeisA099733

open Life OeisA099733.Fast

theorem chk27 : CHK 27 = true := by decide +kernel

end OeisA099733
