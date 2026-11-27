/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/snap/Snapshotter__ReleaseDBSnapshot.lean`
(`snap.Snapshotter.ReleaseDBSnapshot`, `db.go`, added by etcd-io/etcd#22046): proved from its body,
over `sync.Mutex`'s `Lock` and `Unlock` and the map's `delete`. pr-nocrash etcd#22046, 2026-11-27.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter__ReleaseDBSnapshot
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode snap

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]

theorem snap.Snapshotter.ReleaseDBSnapshot.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    snap.Snapshotter.ReleaseDBSnapshot.spec (GF := GF) (hG := hG) := by
  intro ss sd id
  wp_start as #Hss
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  unfold isSnapshotter snapPendingRO
  icases Hss with ⟨-, ⟨%mp, #Hmp, #Hmu⟩, -⟩
  wp_apply wp_with_defer as %defer defer
  wp_apply wp_Lock _ _ $$ [$Hsync $Hmu] as ⟨Hown, ⟨%m, Hm⟩⟩
  wp_apply (wp_mapDelete (K := w64) (V := Unit) mp m id go.uint64 (go.StructType [])) $$ Hm as Hm
  wp_apply wp_Unlock
      (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter
        go!"pendingDBsMu" ss) iprop(∃ m : GMap w64 Unit, ownMap mp (DFrac.own 1) m)
      $$ [$Hsync $Hmu $Hown Hm]
  · iexists _; iexact Hm
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
