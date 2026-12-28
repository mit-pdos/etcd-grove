/-
`daemon.SdNotify(unsetEnvironment, state)` (go-systemd v22, `daemon/sdnotify.go:56`), translated with its body: with `NOTIFY_SOCKET` unset in the
environment the process was launched with, it returns `(false, nil)` at once ("notification not supported"). The other case dials a unixgram
socket, which the network model lacks; this spec does not cover it. (p2-serveclients, 2026-12-28) Lean-first, no Rocq counterpart.
-/
module

public import GooseLang.Ext.Fs.World
public import Proof.github_com.coreos.go_systemd.v22.daemon.Base


@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`SdNotify(u, state)` with `NOTIFY_SOCKET` unset** returns `(false, nil)`. -/
abbrev daemon.SdNotify.spec : Prop :=
  ∀ (u : Bool) (state : GoString), Fs.fsEnv (L := hG.goose_localGS) go!"NOTIFY_SOCKET" = [] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.coreos.go_systemd.v22.daemon }}
    (App (App (Val (@! _root_.Perennial.github_com.coreos.go_systemd.v22.daemon.SdNotify)) (Val #u)) (Val #state))
  {{ RET (PairV #false #GoInterface.nil); True }}

end spec

end EtcdGrove
end Perennial
