/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__RecordSnapshotDrop.lean` (R3-38; S/wal.go:973-988
at the fork's `fc5c79be4`), as `SaveSnapshot`'s on the handle a lock holder finds (`WAL__SaveSnapshot.lean`)
but on the handle `ReadAll` returns (`walOpenWFD`, exclusive): `w.mu` locked (its invariant `True`); no drop
pending: nothing written, the update committed unchanged; a drop pending: the record's data
(`snapDropMagic`, then `MustMarshalMessage(w.drop)`: `walStMarsh`, with the marshaller's `DropOk`), the commit
of `drop hs` (`walTail_append`), the encode (`encoder.encode.specTail`), the `sync` (`WAL.sync.spec`), and
`w.drop = nil`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__RecordSnapshotDrop
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__sync
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.encoder__encodeTail
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.SaveHandle
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllExit
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.HandleAppend
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.HandleLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.DropPure
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.SavePure
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.StreamBound
public import Perennial.Proof.sync.Results
public import Proof.ReceiptTactics

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs WalEnc WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]

/-- The drop record's size, from its encoding's bound. -/
theorem drop_recSize (c : w32) (d : List w8) (hd : d.length < 2 ^ 40) :
    recSize (recOf ⟨snapDropType, hash.crc32.crc32c c d, d⟩) < 2 ^ 47 := by
  have := recSize_le snapDropType (hash.crc32.crc32c c d) d (by decide)
  omega

/-- See the spec file's header. -/
theorem go_etcd_io.etcd.server.v3.storage.wal.WAL.RecordSnapshotDrop.wp_proof
    [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions] (P : WalPbIn GF) (Mr : WalMarshal)
    (hDrop : Mr.DropOk)
    (wp_sync : go_etcd_io.etcd.server.v3.storage.wal.WAL.sync.spec (W := W) P Mr)
    (wp_encodeTail : go_etcd_io.etcd.server.v3.storage.wal.encoder.encode.specTail (W := W) Mr) :
    go_etcd_io.etcd.server.v3.storage.wal.WAL.RecordSnapshotDrop.spec (W := W) P Mr := by
  intro R jr r w dir i pd sized Q
  wp_start as ⟨#Harea, Hw, Hau⟩
  icases (walOpenWFD_iff P Mr w dir i pd).1 $$ Hw with ⟨%h, Hh, %hD, %hmd, %hi, Hpc, Hdrop⟩
  icases walHandleIn_lockFacts P Mr w dir h TailMetaW $$ Hh with ⟨Hh, #Hmu, #Hsync, #Hseg⟩
  icases WalFs.walHandleIn_pkgInit P Mr w dir h TailMetaW $$ Hh with ⟨Hh, #Hwpk0⟩
  ihave %hS := walAreaOk_encState walCodec Mr R jr r $$ Harea
  ihave #Harea0 := Harea
  iunfold WalFs.walAreaOk at Harea0
  icases Harea0 with ⟨#Hinv, -⟩
  try wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  try wp_auto
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply sync.Mutex.wp_Lock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hsync] as ⟨Hown, -⟩
  try wp_auto
  cases pd with
  | none =>
    -- nothing pending: the update committed unchanged
    simp only [walDropOps, List.append_nil] at *
    iapply (wp_notCrashed_acc _ _ rfl)
    iintro Hnc
    ihave Hau := Hau $$ Hnc
    imod walAu_same dir i (fun d => d.sized = sized) (fun d => iprop(notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q d)) $$ Hau
      with ⟨%dc, ⟨Hnc, HQ⟩, -⟩
    imodintro
    iframe Hnc
    dsimp only [walDropPend]
    try wp_auto
    wp_apply sync.Mutex.wp_Unlock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hown]
    · inext; itrivial
    try wp_auto
    iapply HΦ
    ileft
    isplitr
    · ipureintro; rfl
    isplitl [Hh Hpc Hdrop]
    · iapply (walOpenWFD_none P Mr w dir i).1
      iapply (walOpenWFD_iff P Mr w dir i none).2
      iexists h
      dsimp only [walDropPend]
      iframe Hh Hpc Hdrop
      ipureintro; exact ⟨hD, hmd, hi⟩
    iexists dc
    iframe HQ
  | some hs =>
    dsimp only [walDropPend, walDropOps]
    icases Hdrop with ⟨%p, Hdf, %hpn, #Hin, #Hm⟩
    try wp_auto
    simp only [decide_eq_false hpn]
    try wp_auto
    wp_apply wp_string_to_bytes as %ms ⟨Hms, Hmsc⟩
    try wp_auto
    iunfold walStMarsh at Hm
    wp_bind (App (Val (@! go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage)) _)
    iapply Hm
    · iPkgInit
    iintro %d Hd %Hdn
    try wp_auto
    wp_apply wp_slice_append $$ [$Hms $Hmsc $Hd] as %data ⟨Hdata, Hdatac, -⟩
    rw [show ([W8 255, W8 119, W8 97, W8 108, W8 45, W8 115, W8 110, W8 97, W8 112, W8 100, W8 114, W8 111,
      W8 112, W8 0] : List w8) = snapDropMagic from rfl, ← hDrop hs]
    have hsz : (Mr.encDrop hs).length < 2 ^ 40 := by
      rw [hDrop hs, List.length_append]
      have := hS hs
      have : snapDropMagic.length = 14 := rfl
      omega
    iunfold walHandleIn at Hh
    icases Hh with ⟨%lg, %df, %stp, %e, %fp, %lt, %f, %mds, %locks, %lfs, %fd, %dfd, %name, %dnm, %j,
      %rc, Hlg, #Hzap, Hdir, Hdf2, Hdff, Hmd, #Hmds, Hsp, #Hst, Hdec, Hrc, Hns, #Hmu', Henti, Hsnapi,
      He, %Hen, Henc, Htw, Hdh, Hlocks, Hls, Hcap, %Hlt, Hlks, #Hltf, Hfp, Hpipe, #Henv, #Hcrc, #Hwpk,
      Hopen, %Hpure⟩
    obtain ⟨hsplit, hfd, hoff, hszb, ⟨hidx0, hidx1⟩, hmax⟩ := Hpure
    have hidx0' := hidx0 hD.1
    iunfold walTailW at Htw
    icases Htw with ⟨Hf, Hfdo, Hoff, Htk, %m, %bs, Hm, Hbs, %hmb, Hv⟩
    have hfit : ∀ c, RecsFit walCodec (chainRecs walCodec c (opDs Mr (WalOpG.drop hs : WalOpG WalEnt).toM)) :=
      fun c => recsFit_chainRecs_small c _ (by
        intro q hq
        simp only [WalOpG.toM, opDs, List.mem_singleton] at hq
        subst hq
        exact ⟨by show uint.nat snapDropType < 2 ^ 8; decide, hsz⟩)
    have hfit' : (∀ b ∈ ((h.H, h.md, h.cuts, h.o0 + h.out.length, h.ino, none) : TailG).2.2.1,
          b ≤ ((h.H, h.md, h.cuts, h.o0 + h.out.length, h.ino, none) : TailG).1.length) →
        RecsFit walCodec (recsOfSegs walCodec Mr
          ((h.H, h.md, h.cuts, h.o0 + h.out.length, h.ino, none) : TailG).2.1
          (segsOf (histN (((h.H, h.md, h.cuts, h.o0 + h.out.length, h.ino, none) : TailG).1))
            ((h.H, h.md, h.cuts, h.o0 + h.out.length, h.ino, none) : TailG).2.2.1)) →
        RecsFit walCodec (recsOfSegs walCodec Mr
          ((h.H, h.md, h.cuts, h.o0 + h.out.length, h.ino, none) : TailG).2.1
          (segsOf (histN (((h.H, h.md, h.cuts, h.o0 + h.out.length, h.ino, none) : TailG).1 ++
            [WalOpG.drop hs])) ((h.H, h.md, h.cuts, h.o0 + h.out.length, h.ino, none) : TailG).2.2.1)) := by
      intro hc hold
      show RecsFit walCodec (allRecs Mr (h.H ++ [WalOpG.drop hs]) h.md h.cuts)
      rw [allRecs_snoc Mr h.H h.md h.cuts _ hc]
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hold x hx
      · exact hfit _ x hx
    -- the WALs' step bound at a look, raised by the next resolution's receipt, deposited by the commit
    iapply (wp_notCrashed_acc _ _ rfl)
    iintro Hnc
    imod walTail_steps walCodec Mr R jr r dir h.γ
      ((h.H, h.md, h.cuts, h.o0 + h.out.length, h.ino, none) : TailG) $$ Hinv Hnc Htk [Hv]
      with ⟨Hnc, Htk, Hv, #Hstp⟩
    · unfold tailVar; iexact Hv
    imodintro
    iframe Hnc
    simp only [go_etcd_io.etcd.server.v3.storage.wal.SnapDropType]
    wp_raise_receipt Hstp
    -- the commit
    iapply (wp_notCrashed_acc _ _ rfl)
    iintro Hnc
    ihave Hopen : walOpenWI (W := W) w dir i $$ [Hopen]
    · rw [← hi]; iexact Hopen
    imod walTail_append walCodec Mr R jr r w dir i h.γ
      ((h.H, h.md, h.cuts, h.o0 + h.out.length, h.ino, none) : TailG) (WalOpG.drop hs) sized
      Q hfit' (dropOp_noMax hs) h.ino m rfl rfl hmb.2.1.noRz
      $$ Hinv Hnc Htk Hv Hopen Hm Hau Hstp with ⟨Hnc, Htk, Hv, Hopen, #Hlb, HQ, %hcp, Hm⟩
    ihave Hopen : walOpenWI (W := W) w dir h.inc $$ [Hopen]
    · rw [hi]; iexact Hopen
    unfold tailVar
    imodintro
    iframe Hnc
    have hc : ∀ b ∈ h.cuts, b ≤ h.H.length := fun b hb => by
      simpa using walCutPos_le (hcp.1 b hb)
    try wp_auto
    have hT : (W64 6) = snapDropType := rfl
    ipersist «$v0»
    ipersist Hdata
    have hguard := drop_guard Mr h hs hc hsplit hD.1
    unfold dropRec at hguard
    have hpre : h.out ++ h.pend ++ frame (walRecEnc ⟨snapDropType, hash.crc32.crc32c (h.crc Mr)
        (Mr.encDrop hs), Mr.encDrop hs⟩) <+: (tailStream Mr (h.H ++ [WalOpG.drop hs]) h.md h.cuts).drop h.o0 :=
      ⟨[], by rw [List.append_nil]; exact hguard⟩
    ihave %hdl := ownSlice_len $$ Hdata
    have hdn : data ≠ slice.nil := by
      have hpos : 0 < (Mr.encDrop hs).length := by
        rw [hDrop hs, List.length_append]
        have : snapDropMagic.length = 14 := rfl
        omega
      have hne : sint.nat data.len ≠ 0 := by rw [← hdl.1]; omega
      intro h0
      rw [h0] at hne
      exact hne rfl
    wp_apply (wp_encodeTail R jr r e f fd name dir h.γ h.ino
        (h.H ++ [WalOpG.drop hs]) h.md h.cuts h.o0 h.sz h.out h.pend (h.crc Mr) _ snapDropType (Mr.encDrop hs)
        (drop_recSize _ _ hsz) hpre hoff hszb)
      $$ [Henc Hf Hfdo Hoff Htk Hm Hbs Hv «$a0»] as %err ⟨%pend', Henc, #Hrec, Hres⟩
    · iframe Harea Henv Henc
      isplitl [Hf Hfdo Hoff Htk Hm Hbs Hv]
      · iunfold walTailW
        iframe Hf Hfdo Hoff Htk
        iexists m, bs
        iframe Hm Hbs Hv
        ipureintro; exact hmb
      iunfold encRecIn
      iexists _
      iframe «$a0»
      rw [hT]
      iframe #
      have hro : (recOf ⟨snapDropType, 0#32, Mr.encDrop hs⟩).data = some (Mr.encDrop hs) := by
        simp [recOf, snapDropType, crcType]
      rw [hro]
      simp only [recBytes]
      isplitl []
      · isplitr
        · ipureintro; exact hdn
        · iexact Hdata
      · ipureintro; simp
    icases Hres with (⟨%out', %sz', ⟨%herr, %heq, %hs1, %hs2⟩, Htw⟩ | ⟨%herr, #Hrd⟩)
    rotate_left
    · -- the encode failed: the handle lost
      rcases err with ei | _
      rotate_left
      · exact absurd rfl herr
      try wp_auto
      wp_apply sync.Mutex.wp_Unlock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hown]
      · inext; itrivial
      try wp_auto
      iapply HΦ
      iright
      isplitr
      · ipureintro; exact herr
      iframe Hrd
      icases HQ with ⟨%d0, HQ, -⟩
      iexists d0; iexact HQ
    subst herr
    try wp_auto
    -- the handle after the encode
    have heq' : out' ++ pend' = h.out ++ h.pend ++ frame (walRecEnc (dropRec Mr (h.crc Mr) hs)) := by
      unfold dropRec; exact heq
    obtain ⟨hsplit2, hcrc2⟩ := WalHS.split_drop Mr h hs hc hsplit hD.1 out' pend' sz' h.snapi h.enti heq'
    have hmap : (h.H ++ [WalOpG.drop hs]).map WalOpG.toM = h.H.map WalOpG.toM ++ [WalOpG.drop hs] := by
      simp [WalOpG.toM]
    ihave Hh2 : walHandleIn (W := W) P Mr w dir { h with H := h.H ++ [WalOpG.drop hs], out := out', pend := pend', sz := sz', snapi := h.snapi, enti := h.enti } TailMetaW
      $$ [Hlg Hdir Hdf2 Hdff Hmd Hsp Hdec Hrc Hns Henti Hsnapi He Henc Htw Hdh Hlocks Hls Hcap Hlks Hfp
        Hpipe Hopen]
    · iunfold walHandleIn
      iexists lg, df, stp, e, fp, lt, f, mds, locks, lfs, fd, dfd, name, dnm, j, rc
      rw [hcrc2]
      iframe Hlg Hzap Hdir Hdf2 Hdff Hmd Hmds Hsp Hst Hdec Hrc Hns Hmu' Henti Hsnapi He Henc Htw Hdh
        Hlocks Hls Hcap Hlks Hltf Hfp Hpipe Henv Hcrc Hwpk Hopen
      ipureintro
      refine ⟨Hen, Hlt, hsplit2, hfd, hs1, hs2, ⟨fun _ => ?_, ?_⟩, hmax⟩
      · rw [hmap, walLastIdx_drop]; exact hidx0'
      · rw [hmap, walMaxSnapIdx_drop]; exact hidx1
    have hst2 : h.st = walLastHS ((h.H ++ [WalOpG.drop hs]).map WalOpG.toM) := by
      rw [hmap, walLastHS_drop]; exact hD.2
    generalize hh2 : ({ h with H := h.H ++ [WalOpG.drop hs], out := out', pend := pend', sz := sz', snapi := h.snapi, enti := h.enti } : WalHS) = h2
    have e2 : h2.H = h.H ++ [WalOpG.drop hs] ∧ h2.md = h.md ∧ h2.rest = h.rest ∧
        h2.st = h.st ∧ h2.pc = h.pc ∧ h2.inc = h.inc := by
      subst hh2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨eH, emd, erest, est, epc, einc⟩ := e2
    have hrest3 : h2.rest = 0 := by rw [erest]; exact hD.1
    have hst3 : h2.st = walLastHS (h2.H.map WalOpG.toM) := by rw [est, eH]; exact hst2
    have hlenH : h2.H.length = h.H.length + 1 := by rw [eH]; simp
    wp_apply (wp_sync R jr r w dir h2 hrest3) $$ [Hh2] as %err Hres
    · iframe Harea Hh2
    icases Hres with (⟨%herr, Hh, #Hsyn⟩ | ⟨%herr, #Hrd⟩)
    · -- synced: `w.drop = nil`, the handle back
      subst herr
      try wp_auto
      wp_apply sync.Mutex.wp_Unlock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hown]
      · inext; itrivial
      try wp_auto
      iapply HΦ
      ileft
      isplitr
      · ipureintro; rfl
      isplitl [Hh Hpc Hdf]
      · iapply (walOpenWFD_none P Mr w dir i).1
        iapply (walOpenWFD_iff P Mr w dir i none).2
        iexists ({ h2 with out := h2.out ++ h2.pend, pend := [], sz := max h2.sz (h2.o0 + h2.out.length + h2.pend.length) } : WalHS)
        ihave Hh := walHandleIn_win P Mr w dir _ $$ Hh
        dsimp only [walDropPend]
        rw [← epc]
        iframe Hh Hpc Hdf
        ipureintro
        exact ⟨⟨hrest3, hst3⟩, by rw [emd]; exact hmd, by rw [einc]; exact hi⟩
      icases HQ with ⟨%d0, HQ, %hd0⟩
      iexists d0
      iframe HQ
      rw [hd0]
      isplitl []
      · rw [← hi, ← einc]
        simp only at hlenH ⊢
        rw [← hlenH]
        iexact Hsyn
      · iexact Hlb
    · -- the sync failed: the handle lost
      rcases err with ei | _
      rotate_left
      · exact absurd rfl herr
      try wp_auto
      wp_apply sync.Mutex.wp_Unlock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hown]
      · inext; itrivial
      try wp_auto
      iapply HΦ
      iright
      isplitr
      · ipureintro; exact herr
      iframe Hrd
      icases HQ with ⟨%d0, HQ, -⟩
      iexists d0; iexact HQ

end proof

end EtcdGrove
end Perennial
