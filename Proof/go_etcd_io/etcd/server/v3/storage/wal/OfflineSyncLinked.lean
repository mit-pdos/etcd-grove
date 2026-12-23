/- File offset and durability of a sequence of offline WAL appends.
The full byte equality in offlineFileW survives fdatasync unchanged. Its
durable image in offlineFileS includes the zero-filled preallocated tail. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.OfflineWriterLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalFs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [os.Assumptions]

theorem os.offlineFileW_preSeekOk (f : Loc) (fd : w64) (name : GoString)
    (dqf dq : DFrac) (d : OsFd) (size lim : Nat) (hlim : lim ≤ 0xffffffff000) :
    walPreSeekOk (hG := hG) f (os.offlineFileW f fd name dqf dq d size) lim := by
  intro out hout
  iintro %Φ HW HΦ
  iunfold os.offlineFileW at HW
  icases HW with ⟨%m, %ys, %Hok, Hf, Hfd, Ho, Hm, Hbs, #Hinv⟩
  ihave %hfd := osFd_nonneg fd dq d $$ Hfd
  have h1 : 0 ≤ (W64 (out.length : Int)).toInt := by word
  have h2 : (W64 (out.length : Int)).toInt ≤ 0xffffffff000 := by word
  wp_apply (os.File.Seek.wp_proofCur f fd name dqf (W64 (out.length : Int)) hfd h1 h2)
    $$ [$Hf $Ho] as ⟨Hf, Ho⟩
  iapply HΦ
  iunfold os.offlineFileW
  iexists m, ys
  iframe; iframe #
  ipureintro; exact Hok

theorem os.offlineFileW_preSyncOk [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (f : Loc) (fd : w64) (name : GoString) (dqf dq : DFrac) (d : OsFd) (size : Nat) :
    walPreSyncOk (hG := hG) f (os.offlineFileW f fd name dqf dq d size)
      (os.offlineFileS f fd name dqf dq d size) := by
  intro out
  iintro %Φ HW HΦ
  iunfold os.offlineFileW at HW
  icases HW with ⟨%m, %ys, %Hok, Hf, Hfd, Ho, Hm, Hbs, #Hinv⟩
  have hyl : ys.length = m.size := Hok.2.2.2.2.1.trans Hok.1.symm
  wp_apply (walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_Fdatasync
      f fd name dqf dq d m 0 ys (OsMeta.covers_whole m hyl))
    $$ [$Hinv $Hf $Hfd $Hm $Hbs] as %e ⟨Hf, Hfd, Hr⟩
  iapply HΦ
  icases Hr with (⟨%he, Hm, Hbs⟩ | ⟨%he, Hm, Hbs⟩)
  · ileft
    isplitr
    · ipureintro; exact he
    iunfold os.offlineFileS
    iexists m, ys
    iframe; iframe #
    ipureintro; exact Hok
  · iright
    isplitr
    · ipureintro; exact ⟨he.1, he.2.2⟩
    iunfold os.offlineFileW
    iexists m, ys
    iframe; iframe #
    ipureintro; exact Hok

end Perennial.EtcdGrove
