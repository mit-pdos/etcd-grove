/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/snap/Snapshotter__dbFilePath.lean`, over `fmt.Sprintf`
(Perennial's, the real one) of `%016x.snap.db` and `filepath.Join`. #102 item 12, 2026-12-22.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter__dbFilePath
public import Spec.path.filepath.Join
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.OpenNames
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PipeLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendLemmas
public import Proof.fmt.SprintfPure
public import Proof.fmt.WalName

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode snap

/-- `%016x` of a `uint64`, Perennial's `hexPad` as `snapDBName`'s `WalFs.hex16`. -/
private theorem hexPad_hex16 [GooseExts] (x : w64) :
    _root_.Perennial.fmt.hexPad 16 (uint.Z x) = WalFs.hex16 (uint.nat x) := by
  rw [fmt.hexPad16_uint, WalFs.hex16_hexPad]

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [HasExt reflectExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]

theorem snap.Snapshotter.dbFilePath.wp_proof (wp_Join : filepath.Join.spec (GF := GF) (hG := hG)) :
    snap.Snapshotter.dbFilePath.spec (GF := GF) (hG := hG) := by
  intro ss sd id hcl hsd
  wp_start as #Hss
  iunfold isSnapshotter at Hss
  icases Hss with ⟨-, #Hdir, -, -⟩
  iunfold snapDirAddr at Hdir
  try wp_auto
  wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk go.uint64 #id]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  try wp_auto
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  wp_apply fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"%016x.snap.db"
    [.dir (some 16) _root_.Perennial.fmt.verb_x, .lit go!".snap.db"] _ [interface.mkOk go.uint64 #id] _ _
    (by fmt_encode) (by fmt_fits) (.int _ _ _ _ (.uint64 id) .nil) $$ [$Hsl] as %r ⟨-, %hr⟩
  have hr' : r = snapDBName id := by
    rw [hr]
    simp (config := { decide := true }) [_root_.Perennial.fmt.render, _root_.Perennial.fmt.dirOutFn, snapDBName,
      hexPad_hex16]
  subst hr'
  try wp_auto
  wp_apply wp_slice_literal (V := GoString) [sd, snapDBName id]
  isplitr
  · ipureintro; rfl
  iintro %sl2 ⟨Hsl2, -⟩
  try wp_auto
  have hl : (snapDBName id).length = 24 := by simp [snapDBName, WalFs.hex16]
  wp_apply wp_Join _ [sd, snapDBName id] _
    (by simp [_root_.Perennial.strings.joinMax, hl]; omega) $$ [$Hsl2] as %p ⟨%hp, -⟩
  rw [filepath.joinModel_name sd _ hcl (WalFs.cleanSeg_of_nameOk (snapDBName_nameOk id))] at hp
  have hp' : p = snapDBPath sd id := by rw [hp]; simp [snapDBPath]; rfl
  subst hp'
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
