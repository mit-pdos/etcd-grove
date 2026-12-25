/-
`embed.configureClientListeners` (`server/embed/etcd.go:644`) and the three laws its proof takes. (p2-su-start, 2026-12-25) Lean-first, no Rocq counterpart.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.StartParts
public import Spec.go_etcd_io.etcd.pkg.v3.runtime.FDLimit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (Config Etcd peerListener serveCtx)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`cfg.ClientSelfCert()`** with no `--auto-tls`: it returns nil at once. An open obligation: the method is translated by name only. -/
abbrev embed.Config.ClientSelfCert.law : Prop :=
  ∀ (p : Loc) (c : Config), c.ClientAutoTLS' = false →
  {{ (p ↦ c : IProp GF) }}
    (App (Val (p @!! go.GoType.PointerType Config.ty @!! go!"ClientSelfCert")) (Val #()))
  {{ RET #GoInterface.nil; p ↦ c }}

/-- **`runtime.FDLimit()` returns a limit below `2 ^ 31`**, or an error. An open obligation, on the trusted model of `FDLimit`
(`TrustedCode/go_etcd_io/etcd/pkg/v3/runtime.lean`), which returns any `uint64`: a fact of the kernel, not of etcd's code. Linux never lets a process
have a limit above the `fs.nr_open` of the moment it is set (`getrlimit(2)`, `EPERM`; `do_prlimit` in `kernel/sys.c`), whose own greatest value is
`0x7fffffc0` (`sysctl_nr_open_max` in `fs/file.c`, Linux 7.0). The proof needs only `limit < 2 ^ 32 + 150` (`LimitListener.spec`).
The model as it is refutes this law (its count is any `uint64`), so it is discharged by bounding the model's count, never by an axiom beside it. -/
abbrev runtime.FDLimit.lawBound : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.runtime }}
    (App (Val (@! go_etcd_io.etcd.pkg.v3.runtime.FDLimit)) (Val #()))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err); ⌜err = GoInterface.nil → uint.Z n < 2 ^ 31⌝ ∗ fmtErrorOkOrNil err }}

/-- **`configureClientListeners(cfg)`** of one plain client URL at the address `la`, whose connections have the protocols `P` and `Q`: the serving
context, whose listener's connections have them (`embed.configureClientListeners.law`), or an error, and nothing listens. With a limit of 150 file
descriptors or fewer the process ends. -/
abbrev embed.configureClientListeners.spec : Prop :=
  ∀ (la : GoString) (P Q : GoString → Proto GF),
  embed.configureClientListeners.law (GF := GF) (hG := hG) (fun u => iprop(⌜u.Host' = la⌝ ∗ lisAddrProto la P Q))
    (fun l => lisServe l (netAccepted la P Q))

end spec

end EtcdGrove
end Perennial
