/-
Trusted code for `k8s.io/klog/v2`, in namespace `k8s_io.klog.v2` like the generated package (`Code/k8s_io/klog/v2.toml`): its `init`
at `klog_file.go:52` (goose's `init.1`), which the model skips: its docstring says why that is unobservable to the
translated code (etcd-grove#32), and the opaque bodies of two functions. (Its other `init`, `klog.go:426`, goose's
`init.0`, is translated since 2026-12-28.)
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace k8s_io.klog.v2

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `k8s.io/klog/v2`'s `init` (klog v2.140.0) at `klog_file.go:52`: `host = shortHostname(os.Hostname())` (an error leaves `"unknownhost"`). It cannot panic. No translated code reads what it writes (`host`). The model does nothing (etcd-grove#32; until 2026-11-22 the
trust-boundary axiom `initFuncsOk` said it returns). -/
def init.«1».impl : val :=
  λ: <>, #()

/-! ### The names-only functions and methods the axioms speak of (etcd-grove#94 N9a, 2026-12-15)

Each is goose `trusted`: an `opaque` body, the same in every semantics instance, to which the package's
`Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). **Not models**: an `opaque` body, not a
model; the claim made about each is its trust-boundary axiom `X.implOk` (`Proof/k8s_io/klog/v2/ImplOk.lean`). -/

/-- klog v2.140.0 `klog.go:1641-1643` `func Errorf(format string, args ...interface{})`: `logging.printf(severity.ErrorLog, logging.logger, logging.filter, format, args...)`. Claim: `Errorf.implOk`. -/
opaque Errorf.impl [GooseExts] [GoGlobalContext] : val

/-- klog v2.140.0 `klog.go:1605-1607` `func Warningf(format string, args ...interface{})`: `logging.printf(severity.WarningLog, logging.logger, logging.filter, format, args...)`. Claim: `Warningf.implOk`. -/
opaque Warningf.impl [GooseExts] [GoGlobalContext] : val

end code
end

end k8s_io.klog.v2

end Perennial
