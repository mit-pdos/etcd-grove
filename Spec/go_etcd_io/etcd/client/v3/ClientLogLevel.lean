/-
`clientv3.ClientLogLevel()` (`client/v3/logger.go`): the level of the logger a client makes for itself. Lean-first
(#102 item 3, 2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvClientConfig
public import Spec.os.Getenv

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `ETCD_CLIENT_DEBUG` was unset, empty or `true` when the process was launched. -/
def clientDebugOff [ExtSemantics Fs.fsExt] [HasExt Fs.fsExt] : Prop :=
  Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_CLIENT_DEBUG" = go!"" ∨
    Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_CLIENT_DEBUG" = go!"true"

/-- **`ClientLogLevel()`** is `InfoLevel` if the process was launched with `ETCD_CLIENT_DEBUG` unset, empty or `true`.
Another value is parsed as a level, and one that is not a level is reported with `log.Print`, which is not translated. -/
abbrev ClientLogLevel.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt],
  clientDebugOff (hG := hG) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 }}
    (App (Val (@! go_etcd_io.etcd.client.v3.ClientLogLevel)) (Val #()))
  {{ RET #(W8 0); True }}

/-- **`ClientLogLevel()`** whatever `ETCD_CLIENT_DEBUG` is: some level. A text that is not a level's name is reported with
`log.Print`, and the level is then `InfoLevel`. -/
abbrev ClientLogLevel.specAll : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt],
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 }}
    (App (Val (@! go_etcd_io.etcd.client.v3.ClientLogLevel)) (Val #()))
  {{ (lv : _root_.Perennial.go_uber_org.zap.zapcore.Level), RET #lv; True }}

end spec

end EtcdGrove
end Perennial
