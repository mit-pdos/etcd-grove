/- SaveWithVersion syncs the whole .part file after io.Copy. A successful
sync fixes its durable bytes and size. The directory entry is separate. -/
module
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.Fsync
public import Proof.os.File__Sync
public import Proof.io.CopyDefs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode Fs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [GoGlobalContext] {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [os.Assumptions] [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

/-- The predicate on the copied bytes can include the restore witness
or just the observed prefix. No successful RPC is assumed by Fsync. -/
theorem wp_fsync_copy (f : Loc) (fd : w64) (path : GoString) (d : OsFd) (P : List w8 → Prop) :
  {{ osInv (GF := GF) ∗ os.ownFile f fd path (DFrac.own 1) ∗ osFd fd (DFrac.own 1) d ∗
      io.copyDst d.ino P }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Fsync)) (Val #f))
  {{ (err : GoInterface), RET #err;
    os.ownFile f fd path (DFrac.own 1) ∗ osFd fd (DFrac.own 1) d ∗
    ((⌜err = interface.nil⌝ ∗ ∃ (m : OsMeta) (file : List w8),
       osMeta d.ino (DFrac.own 1) m.synced ∗ osBytes d.ino 0 (DFrac.own 1) (file.map durB) ∗
       ⌜io.cpOk m ∧ file.length = m.size ∧ P file⌝) ∨
     (⌜err ≠ interface.nil⌝ ∗ io.copyDst d.ino P)) }} := by
  iintro %Φ ⟨#Hinv, Hfile, Hfd, Hdst⟩ HΦ
  ihave ⟨%m, %bs, Hm, Hb, %h⟩ := io.copyDst_elim d.ino P $$ Hdst
  obtain ⟨hm, hl, hp⟩ := h
  wp_apply go_etcd_io.etcd.client.pkg.v3.fileutil.Fsync.wp_proof os.File.Sync.wp_proof
    f fd path (DFrac.own 1) (DFrac.own 1) d m 0 bs (m.covers_whole hl)
    $$ [$Hinv $Hfile $Hfd $Hm $Hb] as %err ⟨Hfile, Hfd, Hres⟩
  iapply HΦ
  iframe Hfile Hfd
  icases Hres with (⟨%he, Hm, Hb⟩ | ⟨%he, Hm, Hb⟩)
  · ileft
    iframe %he
    iexists m, (bs.map Prod.fst)
    rw [List.map_map, Function.comp_def]
    iframe Hm Hb
    ipureintro
    exact ⟨hm, by rw [List.length_map, hl], hp⟩
  · iright
    iframe %he
    iapply io.copyDst_intro d.ino P m bs hm hl hp $$ [$Hm $Hb]

end Perennial.EtcdGrove.backend.SnapshotPipe
