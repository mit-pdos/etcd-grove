/-
**klog's trust boundary: two methods over `opaque` bodies.** Each is goose `trusted` (`Code/k8s_io/klog/v2.toml`,
`Code/k8s_io/klog/v2/internal/buffer.toml`): its body is an `opaque X.impl` (`TrustedCode/k8s_io/klog/v2.lean`,
`TrustedCode/k8s_io/klog/v2/internal/buffer.lean`), to which the package's `Assumptions` pin the method table entry
(`MethodUnfold`). `X.implSpec impl` is `X.spec` with the body `impl` in place of the entry, the axiom `X.implOk` is
`X.implSpec X.impl`, and `X.wp_proof : X.spec` (the files `<X>.lean`) is a theorem from it. Witnesses: `ImplOkWitness.lean`.
Until 2026-12-28 the boundary was `Errorf` and `Warningf` whole; both are proved over these two, and with them what
those axioms said of the arguments (`klog.argsOk`), the part that had once been false.
-/
module

public import Spec.k8s_io.klog.v2.loggingT__output
public import Spec.k8s_io.klog.v2.internal.buffer.Buffer__FormatHeader

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section stmts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `klog.loggingT.output.spec` of the body `impl` in place of the table entry (applied to the receiver). -/
abbrev klog.loggingT.output.implSpec (impl : val) : Prop :=
  ∀ (s : w32) (b : Loc) (bs : List w8) (depth : w64) (file : GoString) (line : w64),
  (s = W32 1 ∨ s = W32 2) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.klog.v2 ∗
      k8s_io.apiserver.pkg.storage.etcd3.klogSettingsField (GF := GF) go!"toStderr" ↦□ true ∗
      k8s_io.apiserver.pkg.storage.etcd3.klogSettingsField (GF := GF) go!"legacyStderrThresholdBehavior" ↦□ true ∗
      k8s_io.apiserver.pkg.storage.etcd3.klogSettingsField (GF := GF) go!"traceLocation" ↦□ (zero_val k8s_io.klog.v2.traceLocation) ∗
      k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn b bs }}
    (App (App (App (App (App (App (App (App (Val impl) (Val #(globalAddr k8s_io.klog.v2.logging))) (Val #s)) (Val #(null : Loc))) (Val #b)) (Val #depth)) (Val #file)) (Val #line)) (Val #false))
  {{ RET #(); True }}

/-- `klog.Buffer.FormatHeader.spec` of the body `impl` in place of the table entry (applied to the receiver). -/
abbrev klog.Buffer.FormatHeader.implSpec (impl : val) : Prop :=
  ∀ (b : Loc) (bs : List w8) (s : w32) (file : GoString) (line : w64) (now : time.Time) (loc : Loc),
  0 ≤ sint.Z s → now.loc' = loc →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.klog.v2.internal.buffer ∗ globalAddr time.Local ↦□ loc ∗ k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn b bs }}
    (App (App (App (App (App (Val impl) (Val #b)) (Val #s)) (Val #file)) (Val #line)) (Val #now))
  {{ (h : List w8), RET #(); ⌜h ≠ []⌝ ∗ k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn b (bs ++ h) }}

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

include sem in
/-- **Trust-boundary axiom**: `(*loggingT).output` (klog v2.140.0 `klog.go:885-1012`), for a warning or an error, without
a logger, with `alsoToStderr` false, returns. It takes the buffer (which it puts back into the pool) and promises nothing
else: in particular nothing about what is written.

The three settings are the ones its body branches on. `toStderr` and `legacyStderrThresholdBehavior` make it write the
line to standard error and to nothing else: no log file is created, whose failure would end the process. No
`traceLocation` is set, so it appends no stack trace. `s` is a warning or an error: `Fatal` ends the process, and a value
out of range indexes `severityStats` out of bounds. It locks `l.mu` itself, so its caller
must not hold it. Three translated functions lock it: the flag values' `String` methods (`moduleSpec`, `traceLocation`),
which klog's `init` runs, and `VDepth`, only with a `-vmodule` filter set. Each releases it before returning and logs
nothing while it holds it. `mu` is unexported, so no client can hold it.

**What it assumes about standard error**: that the write to `os.Stderr` returns; klog ignores its error. A write to a closed
pipe can end the process with `SIGPIPE`: an exit, not a panic. Perennial leaves the standard streams undefined, so this
cannot be proved. The assumption is not new: the axioms `klog.Errorf.implOk` and
`klog.Warningf.implOk`, which this one replaced (2026-12-28), already contained it. -/
axiom klog.loggingT.output.implOk [_root_.Perennial.k8s_io.klog.v2.Assumptions] :
  klog.loggingT.output.implSpec (GF := GF) (hG := hG) k8s_io.klog.v2.loggingT.output.impl

include sem in
/-- **Trust-boundary axiom**: `(*Buffer).FormatHeader` (klog v2.140.0 `internal/buffer/buffer.go:140-177`) appends a
header, not empty, to the buffer the caller owns, and returns. Which bytes is not said.

It needs no lock: it writes only the caller's buffer (its `Tmp` and its `bytes.Buffer`) and reads the constant
`severity.Char` and two package variables, `Pid`, which its initializer sets, and `Time`, `nil`; klog's own tests alone
write either afterwards. `s` is not negative because Go indexes `severity.Char` with it (a value above `Fatal` is turned
into `Info`). `line` is any: Go turns a negative one into 0, and the digits of any other fit in `Tmp`. `now` is a time as
`time.Now` returns it: `Date` and `Clock` read its location, `time.Local`'s, which nothing writes.

It writes nothing to standard error and assumes nothing about it; the replaced axioms of `Errorf` and `Warningf` contained
this claim too. It is an axiom only because Perennial does not translate `time.Time`'s `Date` and `Clock`
(`notes/perennial-changes.md`). -/
axiom klog.Buffer.FormatHeader.implOk [_root_.Perennial.k8s_io.klog.v2.internal.buffer.Assumptions] :
  klog.Buffer.FormatHeader.implSpec (GF := GF) (hG := hG) k8s_io.klog.v2.internal.buffer.Buffer.FormatHeader.impl

end axioms

end EtcdGrove
end Perennial
