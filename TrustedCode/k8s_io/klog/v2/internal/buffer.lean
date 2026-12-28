/-
Trusted code for `k8s.io/klog/v2/internal/buffer`, in namespace `k8s_io.klog.v2.internal.buffer` like the generated package
(`Code/k8s_io/klog/v2/internal/buffer.toml`): the `opaque` body of `FormatHeader`.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace k8s_io.klog.v2.internal.buffer

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- klog v2.140.0 `internal/buffer/buffer.go:140-177` `func (buf *Buffer) FormatHeader(s severity.Severity, file string,
line int, now time.Time)`: appends `Lmmdd hh:mm:ss.uuuuuu pid file:line] ` to the buffer, through its scratch array `Tmp`.
**Not a model**: an `opaque` body; the claim made about it is `klog.Buffer.FormatHeader.implOk`
(`Proof/k8s_io/klog/v2/ImplOk.lean`). -/
opaque Buffer.FormatHeader.impl [GooseExts] [GoGlobalContext] : val

end code
end

end k8s_io.klog.v2.internal.buffer

end Perennial
