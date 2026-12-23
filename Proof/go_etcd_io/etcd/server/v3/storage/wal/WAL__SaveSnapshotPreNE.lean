/- Lean-first (no Rocq counterpart).

The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__SaveSnapshotPreNE.lean`'s
`WAL.SaveSnapshot.specPreNE` (`wal.Create.specNE`'s): `WAL__SaveSnapshot.lean`'s `wp_proofPre` over a writer called
only with bytes (`encoder.encode.specGNE`) and `WAL.sync.specPreL` at no old locks (`walPreInL … [] …`, which is
`walPreIn` unfolded), keeping the fdatasync's witness `¬ FsNoErrIno`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__SaveSnapshotPreNE
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.encoder__encodeG
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__tail
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__GetIndex
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite
public import Spec.go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessageWalSnap
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CutHdrStream
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshot
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.SnapArg

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs WalEnc WalFs

section pre
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- The same encoder and sync argument works before publication (nil
pipeline) and after it whenever the offset stays below the cut threshold. -/
theorem go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.wp_proofNoCut
    [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions] (Mr : WalMarshal)
    (wp_sync : go_etcd_io.etcd.server.v3.storage.wal.WAL.sync.specPreL (GF := GF))
    (wp_encode : go_etcd_io.etcd.server.v3.storage.wal.encoder.encode.specGNE (GF := GF) (hG := hG))
    (Sv : Loc → SnapshotMetadataM → Bool → Bool → IProp GF) (hSv : WalSnapArgOk Mr Sv)
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_tail : go_etcd_io.etcd.server.v3.storage.wal.WAL.tail.spec (GF := GF) (hG := hG)) :
    ∀ (fp : Loc) (w lg : Loc) (dir : GoString) (mds : GoSlice) (md : List w8) (e lt f : Loc) (snapi enti : w64)
    (W : List w8 → IProp GF) (B : List w8 → List w8 → IProp GF) (S : List w8 → IProp GF)
    (lim : Nat) (out pend : List w8) (c : w32) (sp : Loc) (sm : SnapshotMetadataM) (al cs : Bool),
  fp = null ∨ lim < 64000000 →
  sm.Index' = W64 0 ∨ cs = true → (out ++ pend ++ snapFrame Mr c sm al).length ≤ lim → lim < 2 ^ 47 →
  walPreSyncOk f W S → walPreSeekOk f W lim →
  ⊢ io.writerStreamPNE (wal.fileWi f) (fun ys => ys.length ≤ lim) W B -∗
  {{ globalAddr go_etcd_io.etcd.server.v3.storage.wal.SegmentSizeBytes ↦□ (W64 64000000) ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"fp" w ↦ fp ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"drop" w ↦ (null : Loc) ∗
      encEnv ∗ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.pbutil ∗
      walPreIn w lg dir mds md e lt f snapi enti ∗ ownEncoder e (wal.fileWi f) c pend ∗
      W out ∗ Sv sp sm al cs }}
    (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!!
      go!"SaveSnapshot")) (Val #sp))
  {{ (err : GoInterface), RET #err; Sv sp sm al cs ∗
      ∃ (snapi' enti' : w64), walPreIn w lg dir mds md e lt f snapi' enti' ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"fp" w ↦ fp ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"drop" w ↦ (null : Loc) ∗
      ⌜(snapi' = snapi ∨ snapi' = sm.Index') ∧ (enti' = enti ∨ enti' = sm.Index')⌝ ∗
      ((⌜err = GoInterface.nil⌝ ∗
          ownEncoder e (wal.fileWi f) (hash.crc32.crc32c c (Mr.encSnap sm al)) [] ∗
          S (out ++ pend ++ snapFrame Mr c sm al)) ∨
       (⌜err ≠ GoInterface.nil⌝ ∗ ∃ (c' : w32) (pend' : List w8),
          ownEncoder e (wal.fileWi f) c' pend' ∗
          ((∃ a b : List w8, B a b) ∨ (⌜¬ Fs.FsNoErrIno⌝ ∗ ∃ o : List w8, W o)))) }} := by
  intro fp w lg dir mds md e lt f snapi enti W B S lim out pend c sp sm al cs hncut hcs hlim hlim47 hsync hseek
  iintro #Hw
  wp_start as ⟨#Hseg, Hfp, Hdrop, #Henv, #Hzap, #Hpb, Hpre, He, Hout, Hs⟩
  icases hSv.ne sp sm al cs $$ Hs with ⟨%Hspn, Hs⟩
  try wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  try wp_auto
  simp only [decide_eq_false Hspn]
  try wp_auto
  wp_apply (hSv.validate sp sm al cs hcs) $$ [$Hs] as Hs
  try wp_auto
  have hsz48 : (Mr.encSnap sm al).length < 2 ^ 48 := by
    have h1 := recEnc_length (recOf ⟨snapshotType, hash.crc32.crc32c c (Mr.encSnap sm al), Mr.encSnap sm al⟩)
    have h2 : (walRecEnc ⟨snapshotType, hash.crc32.crc32c c (Mr.encSnap sm al), Mr.encSnap sm al⟩).length ≤
        (snapFrame Mr c sm al).length := by
      unfold snapFrame WalEnc.frame; simp only [List.length_append]; omega
    have h3 : (Mr.encSnap sm al).length ≤
        recSize (recOf ⟨snapshotType, hash.crc32.crc32c c (Mr.encSnap sm al), Mr.encSnap sm al⟩) := by
      have hne : ¬ (snapshotType = crcType ∧ Mr.encSnap sm al = []) := fun h => by
        exact absurd h.1 (by decide)
      unfold recSize recOf; simp only [ite_cond_eq_false _ _ (eq_false hne)]; omega
    unfold walRecEnc at h2
    simp only [List.length_append] at hlim; omega
  wp_apply (hSv.marshal sp sm al cs hsz48) $$ [$Hs] as %d ⟨%Hdn, Hd, Hdc, Hs⟩
  all_goals try (iframe #; done)
  try wp_auto
  iunfold walPreIn at Hpre
  icases Hpre with ⟨%locks, Hlg, #Hlgok, Hdir, Hmd, #Hmds, Hns, #Hmu, Henti, Hsnapi, Hfe, %Hen,
    Hlocks, Hls, Hcap, #Hlt⟩
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hown, -⟩
  try wp_auto
  simp only [go_etcd_io.etcd.server.v3.storage.wal.SnapshotType]
  try wp_auto
  have hT : (W64 5) = snapshotType := rfl
  have hfl : out.length + pend.length +
      (WalEnc.frame (walRecEnc ⟨snapshotType, hash.crc32.crc32c c (Mr.encSnap sm al), Mr.encSnap sm al⟩)).length
      ≤ lim := by
    simp only [snapFrame, List.length_append] at hlim; omega
  have hsz : recSize (recOf ⟨snapshotType, hash.crc32.crc32c c (Mr.encSnap sm al), Mr.encSnap sm al⟩)
      < 2 ^ 47 := by
    have h1 : (walRecEnc ⟨snapshotType, hash.crc32.crc32c c (Mr.encSnap sm al), Mr.encSnap sm al⟩).length =
        recSize (recOf ⟨snapshotType, hash.crc32.crc32c c (Mr.encSnap sm al), Mr.encSnap sm al⟩) :=
      recEnc_length _
    have h2 : (walRecEnc ⟨snapshotType, hash.crc32.crc32c c (Mr.encSnap sm al), Mr.encSnap sm al⟩).length ≤
        (WalEnc.frame (walRecEnc ⟨snapshotType, hash.crc32.crc32c c (Mr.encSnap sm al),
          Mr.encSnap sm al⟩)).length := by
      unfold WalEnc.frame; simp only [List.length_append]; omega
    omega
  ipersist «$v0»
  ipersist Hd
  have hok : (fun ys : List w8 => ys.length ≤ lim)
      (out ++ pend ++ WalEnc.frame (walRecEnc ⟨snapshotType, hash.crc32.crc32c c (Mr.encSnap sm al),
        Mr.encSnap sm al⟩)) := by
    simp only [List.length_append]; omega
  wp_apply (wp_encode e (wal.fileWi f) W B (fun ys => ys.length ≤ lim) out pend c _ snapshotType
      (Mr.encSnap sm al) hsz (fun _ _ hp hy => Nat.le_trans hp.length_le hy) hok)
    $$ [Hw] [He Hout «$r0»] as %err ⟨%pend', He, #Hrec, Hres⟩
  · iexact Hw
  · iframe; iframe #
    iunfold encRecIn
    iexists _
    iframe «$r0»
    rw [hT]
    iframe #
    have hro : (recOf ⟨snapshotType, 0#32, Mr.encSnap sm al⟩).data = some (Mr.encSnap sm al) := by
      simp [recOf, snapshotType, crcType]
    rw [hro]
    simp only [recBytes]
    isplitl []
    · isplitr
      · ipureintro; exact Hdn
      · iexact Hd
    · ipureintro; simp
  icases Hres with (⟨%ys, ⟨%Herr, %Hys⟩, Hout⟩ | ⟨%a, %b, ⟨%Herr, %Hpe, %Hab⟩, Hbad⟩)
  rotate_left
  · -- the encode failed
    rcases err with ei | _
    rotate_left
    · exact absurd rfl Herr
    try wp_auto
    wp_apply wp_Unlock $$ [Hown]
    · iframe
      isplitl []
      · iexact Hmu
      inext; itrivial
    try wp_auto
    iapply HΦ
    isplitl [Hs]
    · iexact Hs
    iexists snapi, enti
    iunfold walPreIn
    isplitl [Hlg Hdir Hmd Hns Henti Hsnapi Hfe Hlocks Hls Hcap]
    · iexists locks
      iframe; iframe #; ipureintro; exact Hen
    iframe Hfp Hdrop
    isplitr
    · ipureintro; exact ⟨Or.inl rfl, Or.inl rfl⟩
    iright
    isplitr
    · ipureintro; exact Herr
    iexists _, _
    iframe He
    ileft; iexists _, _; iexact Hbad
  subst Herr
  have hlen2 : (out ++ ys).length + pend'.length ≤ lim := by
    have := congrArg List.length Hys; simp only [List.length_append] at this ⊢; omega
  have heq : out ++ ys ++ pend' = out ++ pend ++ snapFrame Mr c sm al := by
    rw [List.append_assoc, Hys, snapFrame, List.append_assoc]
  try wp_auto
  wp_apply (hSv.getIndex sp sm al cs) $$ [$Hs] as Hs
  wp_if_destruct
  all_goals (try (wp_apply (hSv.getIndex sp sm al cs) $$ [$Hs] as Hs))
  all_goals (try wp_auto)
  all_goals (try (wp_apply (hSv.getIndex sp sm al cs) $$ [$Hs] as Hs))
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try (wp_apply (hSv.getIndex sp sm al cs) $$ [$Hs] as Hs))
  all_goals (try wp_auto)
  all_goals (
    wp_apply (wp_tail w locks [] lt (DFrac.own 1) (DFrac.own 1)) $$ [Hlocks Hls] as ⟨Hlocks, Hls⟩
    · iframe
    ihave #Hlt0 := Hlt
    iunfold fileutil.lockedFile at Hlt0
    iStructNamed Hlt0
    rw [MethodUnfold.method_unfold (t := go.GoType.PointerType go_etcd_io.etcd.client.pkg.v3.fileutil.LockedFile.ty) (m := go!"Seek")]
    wp_call
    (try wp_auto)
    wp_apply (hseek (out ++ ys) (by omega)) $$ [Hout] as Hout
    · iexact Hout
    (try wp_auto)
    -- A large offset can only occur before the pipeline is installed.
    by_cases Hif : sint.Z (W64 ((out ++ ys).length : Int)) < sint.Z (W64 64000000)
    case' neg =>
      have hfp : fp = null := hncut.resolve_right (by
        intro hsmall
        have hlt : (out ++ ys).length < 64000000 := by omega
        apply Hif
        word)
      subst fp
    all_goals (first | rw [decide_eq_true Hif] | rw [decide_eq_false Hif])
    all_goals (try wp_auto)
    all_goals (
    wp_apply (wp_sync w lg dir mds md e [] lt f _ _ W B S lim (out ++ ys) pend'
      (hash.crc32.crc32c c (Mr.encSnap sm al)) hlen2 hsync) $$ [Hw]
      [Hlg Hdir Hmd Hns Henti Hsnapi Hfe Hlocks Hls Hcap He Hout] as %err2 ⟨Hpre, He, Hres2⟩
    · iexact Hw
    · iframe; iframe #
      iunfold walPreInL; iexists locks; simp only [List.nil_append]
      iframe; iframe #; ipureintro; exact Hen
    try wp_auto
    wp_apply wp_Unlock $$ [Hown]
    · iframe
      isplitl []
      · iexact Hmu
      inext; itrivial
    try wp_auto
    iapply HΦ
    isplitl [Hs]
    · iexact Hs
    iexists _, _
    iunfold walPreInL at Hpre
    simp only [List.nil_append]
    iframe Hfp Hdrop
    isplitl [Hpre]
    · iunfold walPreIn; iexact Hpre
    isplitr
    · ipureintro
      first
        | exact ⟨Or.inl rfl, Or.inl rfl⟩
        | exact ⟨Or.inl rfl, Or.inr rfl⟩
        | exact ⟨Or.inr rfl, Or.inl rfl⟩
        | exact ⟨Or.inr rfl, Or.inr rfl⟩
    icases Hres2 with (⟨%H0, HS⟩ | ⟨%H0, Hbad⟩)
    · ileft
      rw [heq]
      iframe; ipureintro; exact H0
    · iright
      isplitr
      · ipureintro; exact H0
      iexists _, _
      iframe He
      icases Hbad with (Hb | ⟨%Hni, Hw'⟩)
      · ileft; iexists _, _; iexact Hb
      · iright; isplitr
        · ipureintro; exact Hni
        iexists _; iexact Hw'))

/-- **`specPreNES`**: the proof, over any snapshot predicate `Sv` meeting `WalSnapArgOk` (`SnapArg.lean`). -/
theorem go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.wp_proofPreNES
    [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions] (Mr : WalMarshal)
    (wp_sync : go_etcd_io.etcd.server.v3.storage.wal.WAL.sync.specPreL (GF := GF))
    (wp_encode : go_etcd_io.etcd.server.v3.storage.wal.encoder.encode.specGNE (GF := GF) (hG := hG))
    (Sv : Loc → SnapshotMetadataM → Bool → Bool → IProp GF) (hSv : WalSnapArgOk Mr Sv)
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_tail : go_etcd_io.etcd.server.v3.storage.wal.WAL.tail.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.specPreNES (GF := GF) Mr Sv := by
  intro w lg dir mds md e lt f snapi enti W B S lim out pend c sp sm al cs hcs hlim hlim47 hsync hseek
  exact go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.wp_proofNoCut Mr wp_sync wp_encode
    Sv hSv wp_Lock wp_Unlock wp_tail null w lg dir mds md e lt f snapi enti W B S lim out pend c sp
    sm al cs (Or.inl rfl) hcs hlim hlim47 hsync hseek

/-- See the file header. -/
theorem go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.wp_proofPreNE
    [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions] (Mr : WalMarshal)
    (wp_sync : go_etcd_io.etcd.server.v3.storage.wal.WAL.sync.specPreL (GF := GF))
    (wp_encode : go_etcd_io.etcd.server.v3.storage.wal.encoder.encode.specGNE (GF := GF) (hG := hG))
    (wp_Validate : go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite.spec
      (GF := GF) (hG := hG))
    (wp_GetIndex : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.spec (GF := GF)
      (hG := hG))
    (wp_Marshal : go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage.specWalSnap (GF := GF) Mr)
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_tail : go_etcd_io.etcd.server.v3.storage.wal.WAL.tail.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.specPreNE (GF := GF) Mr := by
  intro w lg dir mds md e lt f snapi enti W B S lim out pend c sp sm al cs hcs hlim hlim47 hsync hseek
  have h := go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.wp_proofPreNES Mr wp_sync wp_encode
    (walSnapAt Mr) (walSnapArgOk_frozen Mr wp_Validate wp_GetIndex wp_Marshal) wp_Lock wp_Unlock wp_tail
    w lg dir mds md e lt f snapi enti W B S lim out pend c sp sm al cs hcs hlim hlim47 hsync hseek
  iintro #Hw
  wp_start_folded as Hpre
  wp_apply h $$ [Hw] [Hpre] as %err ⟨-, Hpost⟩
  · iexact Hw
  · iexact Hpre
  iapply HΦ
  iexact Hpost

/-- **`specPreNEOwned`** (2026-12-12, pbfrac): `wp_proofPreNES` at the owned `walSnapOwnAt`. -/
theorem go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.wp_proofPreNEOwned
    [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions] (Mr : WalMarshal)
    (wp_sync : go_etcd_io.etcd.server.v3.storage.wal.WAL.sync.specPreL (GF := GF))
    (wp_encode : go_etcd_io.etcd.server.v3.storage.wal.encoder.encode.specGNE (GF := GF) (hG := hG))
    (wp_Validate : go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite.specOwned
      (GF := GF) (hG := hG))
    (wp_GetIndex : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.specOwned (GF := GF)
      (hG := hG))
    (wp_Marshal : go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage.specWalSnapOwned (GF := GF) Mr)
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_tail : go_etcd_io.etcd.server.v3.storage.wal.WAL.tail.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.specPreNEOwned (GF := GF) Mr := by
  intro w lg dir mds md e lt f snapi enti W B S lim out pend c sp sm al cs hcs hlim hlim47 hsync hseek
  exact go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.wp_proofPreNES Mr wp_sync wp_encode
    (walSnapOwnAt Mr) (walSnapArgOk_owned Mr wp_Validate wp_GetIndex wp_Marshal) wp_Lock wp_Unlock wp_tail
    w lg dir mds md e lt f snapi enti W B S lim out pend c sp sm al cs hcs hlim hlim47 hsync hseek

/-- **`specPreNEOwnedAt`** (2026-12-12, pinsnap; ledger 2026-12-12 G8): `wp_proofPreNES` at `walSnapOwnAtP Mr pc`. -/
theorem go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.wp_proofPreNEOwnedAt
    [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions] (Mr : WalMarshal)
    (wp_sync : go_etcd_io.etcd.server.v3.storage.wal.WAL.sync.specPreL (GF := GF))
    (wp_encode : go_etcd_io.etcd.server.v3.storage.wal.encoder.encode.specGNE (GF := GF) (hG := hG))
    (wp_Validate : go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite.specOwnedAt
      (GF := GF) (hG := hG))
    (wp_GetIndex : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.specOwnedAt (GF := GF)
      (hG := hG))
    (wp_Marshal : go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage.specWalSnapOwnedAt (GF := GF) Mr)
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_tail : go_etcd_io.etcd.server.v3.storage.wal.WAL.tail.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.specPreNEOwnedAt (GF := GF) Mr := by
  intro pc w lg dir mds md e lt f snapi enti W B S lim out pend c sp sm al cs hcs hlim hlim47 hsync hseek
  exact go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.wp_proofPreNES Mr wp_sync wp_encode
    (walSnapOwnAtP Mr pc) (walSnapArgOk_ownedAt Mr pc wp_Validate wp_GetIndex wp_Marshal) wp_Lock wp_Unlock wp_tail
    w lg dir mds md e lt f snapi enti W B S lim out pend c sp sm al cs hcs hlim hlim47 hsync hseek


end pre

end EtcdGrove
end Perennial
