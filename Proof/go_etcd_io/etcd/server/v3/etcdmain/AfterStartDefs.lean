/-
**The decision that the statements after `startEtcd` rest on** (p2-su-after, 2026-12-25; p2-serveclients, 2026-12-28; Lean-first, no Rocq counterpart).

* `etcdmain.notifySocketUnset`: the process was launched with `NOTIFY_SOCKET` unset, so `notifySystemd`'s `daemon.SdNotify` sends nothing
  (`etcdmain.notifySystemd.spec`). With it set, `SdNotify` dials a unixgram socket, which the network model lacks. Whether etcd's main may run with
  it set, through a trusted model of the send or a wrapper that returns first, is an open decision (notes/real-startup-plan.md, B6, T5): this is the
  one place the proofs assume it, and `Stage1.etcdMain_linked` takes it as a premise.

The other decision, signals (B5), is `signal.Notify`'s spec `os.signal.NotifyQuiet.spec os.signal.quietSigs` (nobody sends SIGINT or SIGTERM), a hypothesis of
`osutil.HandleInterrupts.wp_proof` that `etcdmain.MainLaws` keeps as its field `notifyQuiet`. `types.URLs.String` is translated by name only, so
its law (`Spec/go_etcd_io/etcd/client/pkg/v3/types/URLs__String.lean`) stays a hypothesis too.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.StartEtcdDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.PkgInit
public import Proof.go_etcd_io.etcd.pkg.v3.osutil.Base
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLs__String
public import Spec.go_etcd_io.etcd.pkg.v3.osutil.HandleInterrupts
public import Spec.go_etcd_io.etcd.server.v3.etcdmain.notifySystemd

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The process was launched with `NOTIFY_SOCKET` unset** (see the file header: an open decision, B6). -/
def etcdmain.notifySocketUnset : Prop := Fs.fsEnv (L := hG.goose_localGS) go!"NOTIFY_SOCKET" = []

end defs

end EtcdGrove
end Perennial
