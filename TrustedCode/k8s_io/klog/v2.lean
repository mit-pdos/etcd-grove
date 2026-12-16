/-
Trusted code for `k8s.io/klog/v2`, in namespace `k8s_io.klog.v2` like the generated package (`Code/k8s_io/klog/v2.toml`): its `init`
functions, which the models skip: each docstring says why that is unobservable to the
translated code (etcd-grove#32).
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
def init.«0».impl : val :=
  λ: <>, #()

/-- `k8s.io/klog/v2`'s `init` (klog v2.140.0) at `klog.go:426`: the default `logging` thresholds, the `commandLine` flag set's flags (constant, distinct names: a duplicate would panic), and `newFlushDaemon` (built, not started). It cannot panic. Of what it writes, translated code reads only
`logging.verbosity` and `logging.filterLength` (`V`, translated since klog-leaves, 2026-11-23), to which
it writes 0 (`setVState(0, nil, false)`, `klog.go:434`): the zero value `logging` is allocated with
already has them. The model does nothing (etcd-grove#32; until 2026-11-22 the
trust-boundary axiom `initFuncsOk` said it returns). -/
def init.«1».impl : val :=
  λ: <>, #()

/-! ### The names-only functions and methods the axioms speak of (etcd-grove#94 N9a, 2026-12-15)

Each is goose `trusted`: an `opaque` body, the same in every semantics instance, to which the package's
`Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). **Not models**: an `opaque` body, not a
model; the claim made about each is its trust-boundary axiom `X.implOk` (`Proof/k8s_io/klog/v2/ImplOk.lean`). -/

/-- klog v2.140.0 `contextual.go:177-185` `func Background() Logger`: `logging.logger.Logger` if a contextual logger was set, else `klogLogger`. Claim: `Background.implOk`. -/
opaque Background.impl [GooseExts] [GoGlobalContext] : val

/-- klog v2.140.0 `klog.go:1641-1643` `func Errorf(format string, args ...interface{})`: `logging.printf(severity.ErrorLog, logging.logger, logging.filter, format, args...)`. Claim: `Errorf.implOk`. -/
opaque Errorf.impl [GooseExts] [GoGlobalContext] : val

/-- klog v2.140.0 `klog.go:1496-1500` `func (v Verbose) InfoS(msg string, keysAndValues ...interface{})`: if `v.enabled`, `logging.infoS(v.logger, logging.filter, 0, msg, keysAndValues...)`. Claim: `Verbose.InfoS.implOk`. -/
opaque Verbose.InfoS.impl [GooseExts] [GoGlobalContext] : val

/-- klog v2.140.0 `klog.go:1480-1484` `func (v Verbose) Infof(format string, args ...interface{})`: if `v.enabled`, `logging.printf(severity.InfoLog, v.logger, logging.filter, format, args...)`. Claim: `Verbose.Infof.implOk`. -/
opaque Verbose.Infof.impl [GooseExts] [GoGlobalContext] : val

/-- klog v2.140.0 `klog.go:1605-1607` `func Warningf(format string, args ...interface{})`: `logging.printf(severity.WarningLog, logging.logger, logging.filter, format, args...)`. Claim: `Warningf.implOk`. -/
opaque Warningf.impl [GooseExts] [GoGlobalContext] : val

end code
end

end k8s_io.klog.v2

end Perennial
