/-
`StartEtcd`'s first call, the second `Validate` (`StartValidate.lean`), at the linked results of what it calls: the hypotheses left are the two functions
translated by name only that `parse` has too, `net.ParseIP` and `slices.Compact`. (p2-su-start, 2026-12-24) Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.StartValidate
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.ParseLinked

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

/-- See `etcdmain.ownStart_Validate`. -/
theorem etcdmain.ownStart_Validate_linked (wp_ParseIP : _root_.Perennial.net.ParseIP.spec (GF := GF) (hG := hG))
    (wp_Compact : slices.Compact.spec (GF := GF) (hG := hG)) :
    etcdmain.ownStart_Validate.law (GF := GF) (hG := hG) :=
  etcdmain.ownStart_Validate (embed.Config.Validate.wp_linked wp_ParseIP wp_Compact)

end linked

end EtcdGrove
end Perennial
