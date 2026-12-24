/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/Unsaved.lean` (P6 of `notes/etcd-dist-d6.md` §10,
item 3): the update committed and every segment pinned at the step after the logger's check
(`walInv_openAll`, which also gives the WALs' step bound: the first segment's sequence number is below
`2^64`); with no WAL, `readWALNames` fails (`specAbsent`). With one: `readWALNames` over the claim's half,
`parseWALName` of the first name (sequence `first`, so `0` only when nothing was purged: `unsaved_blank`
reads from the WAL's start), `isValidSeq`, `openWALFiles` from 0 in read mode, the decoder over every
segment, and the decode loop as `validSnapshotEntries`' (`VsLoop`, `FilesAt`, `LaterOk`), its accepted
records `UnsAcc`; every return closes the files (the deferred closer) and puts the pin back
(`walInv_unpinAll`) at a step before it. Lean-first.
-/
module

public import Proof.AbstractBullets
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.readWALNames
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.openWALFiles
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.NewDecoder
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.decoder__Decode
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.decoder__LastCRC
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.decoder__UpdateCRC
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__GetType
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__GetCrc
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__Validate
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__GetIndex
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.ReadAllCallees
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.openAtIndexLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.VsePure
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.VseAttemptPure
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.VseErr
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.DecTerm
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.DecStreams
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllTail
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllInv
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllExit
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CloseOpeningFiles
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.VseAttemptLemmas
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Unsaved
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.readWALNamesAbsent
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.parseWALName
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.isValidSeq
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.VsePin
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.NameLoans
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateArea
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreatePure
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CutName
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.UnsavedDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.UnsavedFreshDec
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.UnsavedSoft
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.UnsavedUntouched
public import Spec.fmt.ErrorfErrs

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -9% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

-- Build speed: the unused-variables linter cost 0.6s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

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
variable [os_sem : os.Assumptions] [bufio_sem : _root_.Perennial.bufio.Assumptions]
variable [errs_sem : _root_.Perennial.errors.Assumptions]

-- The put-back of the pin at a step before a return (`walInv_unpinAll`), in `wal.Unsaved.wp_proof`.
set_option hygiene false in
local macro "unsaved_putback" : tactic => `(tactic| (
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod walInv_unpinAll walCodec Mr R jr r dir lay X hj hS $$ Hinv Hnc [Hl Htf Hnf Ho HS Hj] with ⟨Hnc, Hu⟩
  · unfold walPinAllRes; iexists I; iframe; iframe #
  imodintro
  iframe Hnc))

-- `unsaved_putback` after the path was lent (`walInv_dirPath`): the path returned first.
set_option hygiene false in
local macro "unsaved_putbackP" : tactic => `(tactic| (
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod walInv_dirPathRetD walCodec Mr R jr r dir nmd qd lay.j hdn $$ Hinv Hnc Hnf Hpd with ⟨Hnc, Hnf⟩
  imod walInv_unpinAll walCodec Mr R jr r dir lay X hj hS $$ Hinv Hnc [Hl Htf Hnf Ho HS Hj] with ⟨Hnc, Hu⟩
  · unfold walPinAllRes; iexists I; iframe; iframe #
  imodintro
  iframe Hnc))

-- A return of `false`, the pin put back, in `wal.Unsaved.wp_proof`: `t` for a soft blank WAL (`UnsSoft`, F12 (D1)),
-- `u` (U1) for an untouched WAL at a tail not torn (`¬ TailTorn → walNzH d.H = [] → err = nil → False`).
set_option hygiene false in
local macro "unsaved_false" t:term "," u:term : tactic => `(tactic| (
  iapply HΦ
  iframe Hp Hperm Hu
  isplitl [HN Hsf Hcl]
  · unfold walAreaRes; iexists N, h, cl, Wn; iframe
    ipureintro; exact ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2⟩
  iexists o
  iframe HQ
  isplitr
  · ipureintro; exact fun hb => (by cases hb)
  isplitr
  · ipureintro; exact hG _ $t
  isplitr
  · iapply unsaved_clause dir ic (TailTorn walCodec Mr d lay) (TailHard walCodec Mr d lay) _ _ o
      (¬ FsNoErrOn (fun p => p = dir ∨ IsUnder dir p)) (walNzH d.H = []) hfreshU
      (fun hH hnt hnh _ => hSoftF $t hH hnt hnh) $$ Htorn Hhard
  icases Htorn with (%hnt | #Ht)
  · ileft; ipureintro; exact fun _ he hf => $u hnt (hfreshU hf) he
  · iright; iexact Ht))

-- Every file closed and the pin put back at an early return of `false` inside the decode loop, in
-- `wal.Unsaved.wp_proof`.
set_option hygiene false in
local macro "unsaved_close" t:term "," u:term : tactic => `(tactic| (
  ihave Hall := vse_streams dec IoE eof fs fsD kD k off' c' true hkD $$ [Hleft Hk Hdec]
  · iframe
  ihave ⟨HS, Hclo⟩ := vse_close dir lay.segs fs fls lfs htie hcbs $$ [Hall]
  · iframe Hall; iexact Hfrf
  (try wp_auto)
  wp_for_post
  (try wp_auto)
  unsaved_putbackP
  (try wp_auto)
  wp_apply Hclz $$ [Hclo] as %e3 -
  · iexact Hclo
  (try wp_auto)
  unsaved_false $t, $u))

-- `entries && rec.GetType() != EntryType` (after the CRC check, the fork's 200aead), the decoder at CRC `cz`: the
-- `false` return (a record the reader accepts after an entry record; on an untouched WAL at a tail not torn the
-- reader reads only entry records after one, `untRecs_after_ent`); the goal left is the switch's.
set_option hygiene false in
local macro "unsaved_entries" cz:term : tactic => `(tactic| (
  wp_join (Q := fun v => iprop(∃ b : Bool, ⌜v = #b ∧ (b = true → ent = true ∧ rd.typ ≠ entryType)⌝ ∗
      ownRec rcp rd ∗ rec_ptr ↦ rcp))
    at (If _ _ (Val #false)) with [Hr Hrecp]
  · cases ent
    · (try wp_auto)
      iexists false
      iframe
      ipureintro; exact ⟨rfl, fun h => (by cases h)⟩
    · (try wp_auto)
      wp_apply wp_GetType $$ Hr as Hr
      (try wp_auto)
      iexists _
      iframe
      ipureintro
      refine ⟨rfl, fun h => ⟨rfl, fun he => ?_⟩⟩
      first
        | (rw [he] at h; revert h; decide)
        | (simp [he, entryType] at h)
        | (rw [he] at h; simp [entryType] at h)
  iintro ⟨%b, ⟨%hv, %hbent⟩, Hr, Hrecp⟩
  subst hv
  cases b
  rotate_left
  · ihave Hall := vse_streams dec IoE eof fs fsD kD k off' $cz true hkD $$ [Hleft Hk Hdec]
    · iframe
    ihave ⟨HS, Hclo⟩ := vse_close dir lay.segs fs fls lfs htie hcbs $$ [Hall]
    · iframe Hall; iexact Hfrf
    (try wp_auto)
    wp_for_post
    (try wp_auto)
    unsaved_putbackP
    (try wp_auto)
    wp_apply Hclz $$ [Hclo] as %e3 -
    · iexact Hclo
    (try wp_auto)
    unsaved_false (fun hs => absurd ((hrdS hs).2 (hent hs (hbent rfl).1)) (hbent rfl).2),
      (fun hnt hH _ => (hbent rfl).2
        (untRecs_after_ent (hUR hnt hH) (vsLoop_ok hL hgd hnc).2.recs (hentE (hbent rfl).1)))
  (try wp_auto)))

-- A switch case that a CRC record (`hT`) does not take.
set_option hygiene false in
local macro "unsaved_skip" : tactic => `(tactic| (
  wp_if_destruct
  · exfalso
    rw [hT] at Hif
    first
      | (revert Hif; decide)
      | (simp [crcType, entryType, snapDropType, stateType, snapshotType, metadataType] at Hif)))

-- The switch on a CRC record that passed the check (`hT`, the decoder at `rd.crc`): its `CrcType` case, the next
-- record.
set_option hygiene false in
local macro "unsaved_crc_switch" : tactic => `(tactic| (
  ihave Hleft := leftS_merge fs fsD kD k hkD $$ [Hleft Hk]
  · iframe
  wp_apply wp_GetType $$ Hr as Hr
  unsaved_skip
  unsaved_skip
  unsaved_skip
  unsaved_skip
  unsaved_skip
  wp_if_destruct
  · (try wp_auto)
    wp_for_post
    wp_apply (wp_Decode walCodec dec rcp IoE eof ueof (fsD.drop k) off' rd.crc rfl)
      $$ [Hdec Hr] as %e' Hpost
    · iframe Hdec Hde; iapply ownRec_any $$ Hr
    iframe
    iexists acc ++ [rd], fsD.drop k, kD + k, off', rd.crc, e', ent
    iframe
    ipureintro
    exact ⟨hL', hFA', hLO', hkD', hacc', hent', hentE'⟩
  · exfalso; exact Hif hT))

/-- See the spec file's header. -/
theorem wal.Unsaved.wp_proof
    [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
    (Mr : WalMarshal) (U : WalUnmarshal) (hU : U.Ok Mr) (hUs : U.SnapCoh)
    (hEnv : WalDecEnvSupply (GF := GF))
    (wp_IsEof : errors.IsPathErrnoEof.spec (GF := GF) (hG := hG))
    (wp_Term : errors.IsPathErrnoTerm.spec (GF := GF) (hG := hG))
    (wp_names : go_etcd_io.etcd.server.v3.storage.wal.readWALNames.spec (GF := GF) (hG := hG))
    (wp_namesAbs : go_etcd_io.etcd.server.v3.storage.wal.readWALNames.specAbsent (GF := GF) (hG := hG))
    (wp_parse : go_etcd_io.etcd.server.v3.storage.wal.parseWALName.spec (GF := GF) (hG := hG))
    (wp_valid : go_etcd_io.etcd.server.v3.storage.wal.isValidSeq.spec (GF := GF) (hG := hG))
    (wp_openFiles : go_etcd_io.etcd.server.v3.storage.wal.openWALFiles.spec (GF := GF) (hG := hG))
    (wp_NewDecoder : go_etcd_io.etcd.server.v3.storage.wal.NewDecoder.spec (GF := GF) (hG := hG))
    (wp_Decode : go_etcd_io.etcd.server.v3.storage.wal.decoder.Decode.spec (GF := GF) (hG := hG))
    (wp_LastCRC : go_etcd_io.etcd.server.v3.storage.wal.decoder.LastCRC.spec (GF := GF) (hG := hG))
    (wp_UpdateCRC : go_etcd_io.etcd.server.v3.storage.wal.decoder.UpdateCRC.spec (GF := GF) (hG := hG))
    (wp_Errorf : fmt.ErrorfErrs.spec (GF := GF) (hG := hG))
    (wp_GetType : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.GetType.spec (GF := GF) (hG := hG))
    (wp_GetCrc : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.GetCrc.spec (GF := GF) (hG := hG))
    (wp_Validate : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.Validate.spec (GF := GF) (hG := hG))
    (wp_SnapIndex : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.spec (GF := GF) (hG := hG))
    (wp_UnmarshalSnap : go_etcd_io.etcd.pkg.v3.pbutil.MustUnmarshalMessage.specWalSnap (GF := GF) (hG := hG) U)
    (wp_Stat : os.File.Stat.spec (GF := GF) (hG := hG))
    (wp_Size : os.fileStat.Size.spec (GF := GF) (hG := hG))
    (wp_FName : os.fileStat.Name.spec (GF := GF) (hG := hG)) :
    wal.Unsaved.spec (W := W) Mr := by
  intro lg R jr r dir nm qp Q ic cln hin hnmO hr hdl
  have hpf : PathFits dir := ⟨by have := hdl.1; omega, hdl.2⟩
  have hdl' : dir.length < 4096 := hpf.1
  wp_start as ⟨#Hzap, #Hok, Hp, Hres, Hperm, Hu, Hau, Hcln⟩
  ihave #Hok' := Hok
  iunfold WalFs.walAreaOk at Hok'
  icases Hok' with ⟨#Hinv, #Hosi, #Hsi, %hrb0, %hrb1, -⟩
  icases walAreaRes_open jr $$ Hres with ⟨%N, %h, %cl, %Wn, HN, Hsf, %hok, Hcl⟩
  have hnm := hin.1
  icases osPathS_callKey R r _ jr $$ Hp with ⟨Hp, %hkc⟩
  have hkd : callKey R dir = callKey R r := by rw [dir_child hin]; exact hkc nm
  have hdc := dir_child hin
  ihave %hlgn := zapLoggerOk_ne_null lg $$ Hzap
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  rw [decide_eq_false hlgn]
  (try wp_auto)
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod walInv_openAllC walCodec Mr R jr r dir nm N _ h Wn Q ic hin (hok.1 nm hnm) cln
    $$ Hinv Hsi Hnc Hu Hau HN Hsf Hcln with ⟨Hnc, HN, Hsf, %o, HQ, Hcase⟩
  icases Hcase with (⟨⟨%ho, %hNnm, %hcn⟩, Hu⟩ | ⟨%d, %lay, %X, %hj, ⟨%hle, %hpin⟩, Hpin, #Hstp, #Htorn, #Hhard, -, %htz⟩)
  · -- no WAL: `readWALNames` fails
    subst ho
    imodintro
    iframe Hnc
    (try wp_auto)
    rw [hdc]
    wp_apply wp_namesAbs lg r nm R jr (DFrac.own qp) 1 N (DFrac.own (1 : Qp).half) h hnmO hNnm hcn $$ [Hp Hperm HN] as %rn %err
      ⟨Hp, Hperm, HN, %e, %herr, -, -⟩
    · iframe; iframe #
    subst herr
    (try wp_auto)
    iapply HΦ
    iframe Hp Hperm Hu
    isplitl [HN Hsf Hcl]
    · unfold walAreaRes; iexists N, h, cl, Wn; iframe
      ipureintro; exact ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2⟩
    iexists none
    iframe HQ
    isplitr
    · ipureintro; exact fun hb => (by cases hb)
    isplitr
    · ipureintro; exact fun _ ⟨_, h, _⟩ => by cases h
    isplitr
    · ileft; ipureintro; rintro ⟨-, _, h, _⟩; cases h
    ileft; ipureintro; exact fun _ _ ⟨_, h, _⟩ => by cases h
  · -- a WAL: every segment pinned
    obtain ⟨hljr, hX, hcoh, habs, hid, hnd, hsn⟩ := hpin
    -- (option 1) a fresh WAL at a clean incarnation: the pinned history is empty too
    have hfreshU : (∃ dc : WalDur, o = some dc ∧ walNzH dc.H = [] ∧ dc.cut = 0 ∧ dc.pur = 0) → walNzH d.H = [] := by
      rintro ⟨dc, rfl, hH, -, -⟩
      have h' : walDurLe dc d := hle
      rw [← h'.1]; exact hH
    -- (F12 (D1)) a soft blank WAL (`UnsSoft`); the clean token's zeroed tail is one
    have hsoftCl : cln = true → walNzH d.H = [] → UnsSoft walCodec Mr d lay := fun hc hH =>
      ⟨hH, tailZeros_not_tailTorn _ _ (htz hc), tailZeros_not_tailHard _ _ (htz hc)⟩
    have hG : ∀ e : GoInterface, (UnsSoft walCodec Mr d lay → ¬ FsNoErrOn (fun p => p = dir ∨ IsUnder dir p)) →
        (cln = true → (∃ dc : WalDur, o = some dc ∧ walNzH dc.H = [] ∧ dc.cut = 0 ∧ dc.pur = 0) →
          (false = true ∧ e = GoInterface.nil) ∨ ¬ FsNoErrOn (fun p => p = dir ∨ IsUnder dir p)) :=
      fun _ h hc hf => Or.inr (h (hsoftCl hc (hfreshU hf)))
    have hSoftF : (UnsSoft walCodec Mr d lay → ¬ FsNoErrOn (fun p => p = dir ∨ IsUnder dir p)) →
        walNzH d.H = [] → ¬ TailTorn walCodec Mr d lay → ¬ TailHard walCodec Mr d lay →
          ¬ FsNoErrOn (fun p => p = dir ∨ IsUnder dir p) :=
      fun h hH hnt hnh => h ⟨hH, hnt, hnh⟩
    unfold walPinAllRes
    icases Hpin with ⟨%I, #Hkey, Hl, ⟨Htf, Hnf⟩, Ho, HS, Hj⟩
    icases walLockedTokI_incQ (W := W) I $$ Hl with ⟨HI, Hl⟩
    imod walInv_dirPath walCodec Mr R jr r dir I lay.j X [] $$ Hinv Hnc Hnf Hkey HI
      with ⟨Hnc, HI, %nmd, %qd, %hdn, Hnf, Hpd⟩
    ihave Hl := Hl $$ HI
    imodintro
    iframe Hnc
    ihave %hstl := preceipt_lt _ $$ Hstp
    have hHl : d.H.length < 2 ^ 62 := by have := hrb0.receiptBound_le; omega
    have hS : ∀ g ∈ lay.segs, g.om.size = g.bs.length := fun g hg => (habs.metas g hg).1
    rw [← hkd]
    wp_apply wp_names lg dir R lay.j (DFrac.own qd) 1 (.except X) (DFrac.own (1 : Qp).half) hj
      $$ [Hpd Hperm Hj] as %rn %err ⟨Hpd, Hperm, Hj, Hnm⟩
    · iframe; iframe #
    -- `names[0]`: the first segment's, sequence `first`
    obtain ⟨g0, hg0⟩ : ∃ g0, lay.segs[0]? = some g0 := by
      cases hc : lay.segs with
      | nil => exact absurd hc habs.nonempty
      | cons g _ => exact ⟨g, rfl⟩
    obtain ⟨ix0, hix0⟩ := habs.seqName 0 g0 hg0
    have hs0 := (scanWalName_walFileName (lay.first + 0) ix0)
    rw [← hix0] at hs0
    have hg0m : g0 ∈ lay.segs := List.mem_of_getElem? hg0
    have hg0N : (NameSet.except X).Mem g0.name := fun hbX => by
      have h1 := (hsn.1 g0 hg0m).1
      rw [hX _ hbX] at h1
      cases h1
    have hg0S : (hj.cur !! g0.name).isSome := by rw [(hsn.1 g0 hg0m).2]; rfl
    icases Hnm with (⟨%ws, ⟨%herr, %hout⟩, Hws⟩ | ⟨%e, %herr, #He, #Ht, %hrw⟩)
    rotate_left
    · -- `readWALNames` failed: `ReadDir` on `dir` (its witness), as the first segment's name parses
      subst herr
      unsaved_putbackP
      (try wp_auto)
      unsaved_false (fun _ hno => hrw.elim
        (fun h => h ⟨hno.mono (fun p hp => Or.inl hp), hpf, hno.mono (fun _ h => h.elim)⟩)
        (fun h => h g0.name hg0N hg0S ⟨hs0.1, _, _, hs0.2⟩)), (fun _ _ he => by cases he)
    subst herr
    have hnmf := walLay_nameFmt habs
    have hws : ws = lay.segs.map (·.name) :=
      walNamesOut_segs hX hsn habs.names.1 hnd habs.names.2 hnmf hout
    (try wp_auto)
    have hws0 : ws[0]? = some g0.name := by rw [hws, List.getElem?_map, hg0]; rfl
    ihave %hwl := ownSlice_len $$ Hws
    have hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z rn.len := by
      have h1 : 0 < ws.length := by
        cases ws with
        | nil => simp at hws0
        | cons _ _ => simp
      have : sint.nat rn.len = (sint.Z rn.len).toNat := rfl
      have h0 : sint.Z (W64 0) = 0 := rfl
      omega
    simp only [hb0, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index rn (sint.Z (W64 0)) ws (DFrac.own 1) g0.name hb0.1 $$ [Hws] as Hws
    · iframe; ipureintro; exact hws0
    wp_apply wp_parse as %sq %ix %perr %hparse
    obtain ⟨hsuf, hscan⟩ := scanWalName_walFileName (lay.first + 0) ix0
    rw [← hix0] at hsuf hscan
    obtain ⟨hpe, hsq, hix⟩ := hparse.1 _ _ hsuf hscan
    subst hpe hsq hix
    (try wp_auto)
    have hfl : lay.first < 2 ^ 62 := by
      have h1 := habs.cuts.2.2
      have h2 := habs.cuts_le
      have h3 : 0 < lay.segs.length := List.length_pos_iff.2 habs.nonempty
      omega
    by_cases hf0 : lay.first = 0
    rotate_left
    · -- not sequence 0 (segments purged): `false`
      have e : decide (W64 ↑(lay.first + 0) = W64 0) = false := by
        rw [decide_eq_false_iff_not]; intro h0; apply hf0; word
      rw [e]
      unsaved_putbackP
      (try wp_auto)
      unsaved_false (fun hs => absurd (fresh_one_seg habs hs.1).1 hf0), (fun _ hH _ => absurd (fresh_one_seg habs hH).1 hf0)
    have e : (W64 ↑(lay.first + 0) = W64 0) := by rw [hf0]; rfl
    simp only [e, _root_.decide_true, Bool.not_true]
    (try wp_auto)
    by_cases hix : W64 ↑ix0 = W64 0
    rotate_left
    · -- index not 0: `false` (a fresh WAL's first segment is `Create`'s, index 0: `nameZero`)
      simp only [hix, decide_false, Bool.not_false]
      unsaved_putbackP
      (try wp_auto)
      have hix' : walNzH d.H = [] → False := fun hH => absurd (by
        obtain ⟨sq, hsq⟩ := habs.nameZero hf0 g0 hg0
        have hs1 := (scanWalName_walFileName sq 0).2
        rw [← hsq, hs0.2] at hs1
        injection hs1 with _ h2 <;> exact h2) hix
      unsaved_false (fun hs => (hix' hs.1).elim), (fun _ hH _ => hix' hH)
    simp only [hix, _root_.decide_true, Bool.not_true]
    (try wp_auto)
    have hwsN : ∀ n ∈ ws, ∃ s i, n = fmt.walNameStr s i := by
      intro n hn
      rw [hws] at hn
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hn
      obtain ⟨sq, ix, hgn⟩ := hnmf g hg
      exact ⟨_, _, by rw [hgn, walFileName_walNameStr]⟩
    wp_apply wp_valid lg rn ws (DFrac.own 1) hwsN $$ [Hws] as Hws
    · iframe
    have hvb : walNzH d.H = [] → walSeqOk 0 (ws.map walNameSeq) = true := fun hH => by
      obtain ⟨-, g, hg⟩ := fresh_one_seg habs hH
      rw [hws, hg]
      simp only [List.map_cons, List.map_nil]
      exact walSeqOk_single _
    generalize hvd : walSeqOk 0 (ws.map walNameSeq) = vb at hvb
    cases vb
    · -- not consecutive: `false` (a fresh WAL has one segment)
      simp only [Bool.not_false]
      unsaved_putbackP
      (try wp_auto)
      unsaved_false (fun hs => absurd (hvb hs.1) (by simp)), (fun _ hH _ => absurd (hvb hH) (by simp))
    simp only [Bool.not_true]
    (try wp_auto)
    -- every segment opened read-only from the first
    have hwl : ws.length = lay.segs.length := by rw [hws, List.length_map]
    ihave #Hw : (wal.walInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    ihave #Hosp := wal_osInit $$ Hpkg
    iapply wp_segs_size _ _ _ _ rfl _ $$ HS
    iintro %hsz0 HS
    have hsz : ∀ g ∈ lay.segs, g.bs.length + 2 ^ 12 < 2 ^ 62 := fun g hg => by
      have h1 := hsz0 g hg; rw [hS g hg] at h1; omega
    (try wp_auto)
    have hopen := walOpenNames_ok 0 hX hsn hnmf hout hws
    have hcbs : ∀ g ∈ lay.segs, os.closeErrMax (child dir g.name) ≤ wal.closeMsgMax := fun g hg => by
      obtain ⟨sq, ix, hn⟩ := hnmf g hg
      exact wal.closeBound_of hdl' (by rw [hn, walFileName_length]; decide)
    have h0 : sint.nat (W64 0) = 0 := rfl
    wp_apply wp_openFiles lg dir rn ws (DFrac.own 1) (W64 0) false (lay.segs.map (·.ino))
        R lay.j (DFrac.own qd) 1 (.except X) (DFrac.own (1 : Qp).half) hj (by decide) (by rw [h0]; omega)
        (by rw [h0]; simp [hwl]) hpf (by rw [h0]; exact hopen)
      $$ [Hpd Hperm Hj Hws] as %rsl %lsl %clo %err2 ⟨Hpd, Hperm, Hj, Hws, Hopen⟩
    · iframe; iframe #
    icases Hopen with (⟨%frs, %lfs, ⟨%herr2, %hfl, %hll⟩, Hrsl, Hrc, Hlsl, Hlc, Hfiles, Hclz⟩ |
      ⟨%e, %herr, #He, -, Hte⟩)
    rotate_left
    · -- `openWALFiles` failed: an open of a segment under `dir` (its witness)
      subst herr
      icases Hte with (%hw | ⟨-, %hbad⟩)
      · cases hw
      obtain ⟨b, hb, hnb⟩ := hbad
      rw [List.drop_zero, hws] at hb
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hb
      have hgl : g.name.length ≤ 255 := by
        obtain ⟨sq, ix, hn⟩ := hnmf g hg
        rw [hn, walFileName_length]; decide
      unsaved_putbackP
      (try wp_auto)
      unsaved_false (fun _ hno => hnb ⟨hno.mono (fun p hp => Or.inr (hp ▸ Or.inr ⟨g.name, by simp⟩)),
        pathFits_of_dirFits hdl hgl⟩), (fun _ _ he => by cases he)
    subst herr2
    iunfold wal.walCloser at Hclz
    icases Hclz with ⟨%hcl, #Hclz⟩
    (try wp_auto)
    -- the decoder over the opened files
    subst hws
    rw [List.drop_zero] at *
    rw [List.length_map] at hfl hll
    ihave ⟨%IoE, %eof, %ueof, #Hde, %hIo⟩ := hEnv $$ Hpkg
    obtain ⟨hIo, hIoN, hIoW⟩ := hIo
    ihave #Hde' := Hde
    iunfold decEnv at Hde'
    icases Hde' with ⟨-, -, -, -, #Hbufio, #Heof, #Hueof, -, #Hcrc, -, -⟩
    ihave ⟨#Heofa, %hIoEof⟩ := isEofOk_eof IoE eof ueof $$ [Hde]
    · iunfold decEnv at Hde
      icases Hde with ⟨-, -, -, -, -, -, -, #Hok, -⟩
      iexact Hok
    have hsz' : ∀ g ∈ lay.segs, g.om.size = g.bs.length ∧ g.bs.length + 2 ^ 12 < 2 ^ 62 :=
      fun g hg => ⟨hS g hg, hsz g hg⟩
    ihave ⟨%fs, %fls, ⟨%htie, %hfr⟩, Hdf, Hlk, #Hfrf⟩ := walDecFiles_mk wp_Stat wp_Size wp_FName wp_IsEof
      wp_Term IoE hIo eof hIoEof false dir lay.segs frs lfs hfl hll hsz' $$ [Hfiles HS]
    · iframe Hfiles
      isplitl []
      · iexact Hosi
      isplitl []
      · iexact Heof
      isplitl []
      · iexact Hosp
      isplitl []
      · iexact Heofa
      unfold segHalves segRes
      iexact HS
    subst hfr
    rw [List.map_map] at *
    wp_apply wp_NewDecoder rsl fs IoE eof $$ [Hrsl Hdf] as %dI ⟨%dec, %hdI, Hrsl, Hdec⟩
    · iframe; iframe #
    subst hdI
    (try wp_auto)
    -- the pure facts of the files
    have hbs : fs.map (·.bs) = lay.segs.map segImg :=
      decFiles_bs htie.1 (fun k F g h1 h2 => (htie.2.2 k F g h1 h2).1)
    have hkk : 0 < lay.segs.length := List.length_pos_iff.2 habs.nonempty
    have hFA : FilesAt walCodec (fs.map (·.bs)) 0 0#32 := by
      have := walFilesAt walCodec_ok habs hid.1 hid.2.1 0 hkk
      rwa [List.drop_zero, ← hbs] at this
    have hLO : LaterOk walCodec (fs.map (·.bs)) := by
      have := walLaterOk habs hid.1 hid.2.1 0
      rwa [List.drop_zero, ← hbs] at this
    have hR0 := readFiles_ok' walCodec_ok hU habs hid.1 hid.2.1 0 lay.segs List.drop_zero
      habs.nonempty (fs.map (·.bs)) hbs
    -- (F12 (D1)) a soft blank WAL's reader: `Create`'s three records, entry records, then a soft stop
    have hR0S : UnsSoft walCodec Mr d lay → ∃ Y : List WalRec, (∀ y ∈ Y, y.typ = entryType) ∧
        (rdRest walCodec (fs.map (·.bs)) 0 0#32).recs = recsOf walCodec Mr d.metadata [] ++ Y ∧
        ((rdRest walCodec (fs.map (·.bs)) 0 0#32).stop = .eof ∨
          (rdRest walCodec (fs.map (·.bs)) 0 0#32).stop.unexpectedEOF = true) := fun hs => by
      rw [rdRest_start, hbs]
      exact unsaved_soft_read walCodec_ok habs hid.1 hid.2.1 hs
    -- (U1) an untouched WAL at a tail not torn: the reader reads `Create`'s records, then a pending entry run
    have hUR : ¬ TailTorn walCodec Mr d lay → walNzH d.H = [] →
        UntRecs Mr d.metadata (rdRest walCodec (fs.map (·.bs)) 0 0#32).recs :=
      fun hnt hH => untouched_recs habs hid.1 hid.2.1 hH hnt _ hbs
    ihave %hnn := decEnv_nonnil IoE eof ueof $$ Hde
    irename «$r0» => Hrec0
    generalize «$r0_ptr» = rcp at *
    wp_apply (wp_Decode walCodec dec rcp IoE eof ueof fs 0 0#32 rfl) $$ [Hdec Hrec0] as %err0 Hpost
    · iframe Hdec Hde
      unfold ownRecAny
      iexists _
      iexact Hrec0
    (try wp_auto)
    ihave HI : (∃ (acc : List WalRec) (fsD : List (DecFile GF)) (kD off : Nat) (c : w32) (e : GoInterface)
        (ent : Bool),
        "err" ∷ err_ptr ↦ e ∗
        "Hpost" ∷ decPost walCodec dec rcp IoE eof ueof fsD off c e ∗
        "Hleft" ∷ ([∗list] F ∈ fs.take kD, ∃ q, F.S q) ∗
        "entries" ∷ entries_ptr ↦ ent ∗
        "%hinv" ∷ ⌜VsLoop walCodec (rdRest walCodec (fs.map (·.bs)) 0 0#32) acc (fsD.map (·.bs)) off c ∧
          FilesAt walCodec (fsD.map (·.bs)) off c ∧ LaterOk walCodec (fsD.map (·.bs)) ∧ fsD = fs.drop kD ∧
          UnsAcc U (acc.map (fun r => (r.typ, r.data))) ∧
          (UnsSoft walCodec Mr d lay → ent = true → (recsOf walCodec Mr d.metadata []).length ≤ acc.length) ∧
          (ent = true → ∃ x ∈ acc, x.typ = entryType)⌝ : IProp GF)
        $$ [err Hpost entries]
    · iexists [], fs, 0, 0, 0#32, err0, false
      simp only [List.map_nil, List.take_zero, List.drop_zero]
      iframe
      isplitl []
      · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
      ipureintro
      exact ⟨vsLoop_start _ _, hFA, hLO, trivial, UnsAcc.nil U, fun _ h => (by cases h), fun h => by cases h⟩
    irename «rec» => Hrecp
    wp_for HI
    obtain ⟨hL, hFAi, hLOi, hkD, hacc, hent, hentE⟩ := hinv
    (try wp_auto)
    rcases e with ei | _
    · -- the loop's exit
      dsimp only
      (try wp_auto)
      simp only [intoVal_eq_iff, Bool.false_eq_true, decide_false, _root_.decide_true, ↓reduceIte]
      (try wp_auto)
      iunfold decPost at Hpost
      icases Hpost with ⟨Hpb, #Hans, #Hue⟩
      -- (F12 (D1)) the error is the reader's stop's, a failed `Unmarshal` included (`rdRest_goFail`)
      ihave ⟨Hall, #Hcase⟩ := vse_exit_streamsS walCodec_ok dec rcp IoE eof ueof fs fsD kD off c
        (GoInterface.ok ei) _ acc hL hLOi hkD (by simp) $$ [Hpb Hleft]
      · iframe
      ihave ⟨HS, Hclo⟩ := vse_close dir lay.segs fs fls lfs htie hcbs $$ [Hall]
      · iframe Hall; iexact Hfrf
      iunfold decAns at Hans
      icases Hans with (%hn0 | #Hans)
      · exact absurd hn0 (by simp)
      ihave %hueofp := decEnv_ueof_ptr IoE eof ueof $$ Hde
      wp_join (Q := fun v => iprop(∃ b : Bool, ⌜v = #b⌝ ∗ err_ptr ↦ GoInterface.ok ei ∗
          (if b then ⌜UnsSoft walCodec Mr d lay → ¬ FsNoErrOn (fun p => p = dir ∨ IsUnder dir p)⌝
           else ⌜∃ rest, (rdRest walCodec (fs.map (·.bs)) 0 0#32).recs = acc ++ rest ∧
            ∀ y ∈ rest.head?, y.typ = 0#64⌝)))
        at (If _ _ (Val #false)) with [err]
      · iunfold isEofAns at Hans
        wp_apply Hans as %b1 %hb1
        subst hb1
        by_cases heof : GoInterface.ok ei = eof
        · simp only [heof, _root_.decide_true]
          (try wp_auto)
          iexists false
          isplitr
          · ipureintro; rfl
          iframe err
          simp only [Bool.false_eq_true, ↓reduceIte]
          icases Hcase with (⟨%h, -⟩ | ⟨%hio, -⟩)
          · ipureintro; exact ⟨[], by rw [h.1, List.append_nil], by simp⟩
          · exact absurd (heof ▸ hio) hIoEof
        · simp only [heof, decide_false]
          (try wp_auto)
          -- `errors.Is(err, io.ErrUnexpectedEOF)`: `true` at a soft stop, `false` on an I/O error; it returns
          icases Hcase with (⟨%hrec, #HuS⟩ | ⟨%hio, #Hn⟩)
          · by_cases hfr : UnsSoft walCodec Mr d lay
            · -- a soft blank WAL: the reader stopped at a stop `errors.Is` takes for `io.ErrUnexpectedEOF`
              have hu : (rdRest walCodec (fs.map (·.bs)) 0 0#32).stop.unexpectedEOF = true := by
                obtain ⟨-, -, -, hst⟩ := hR0S hfr
                rcases hst with h | h
                · exfalso; apply heof; have h2 := hrec.2; rw [h] at h2; exact h2
                · exact h
              ihave #Hy := decUeS_yes_elim ueof (GoInterface.ok ei) _ hu $$ HuS
              iunfold errIsYes at Hy
              wp_apply Hy
              (try wp_auto)
              iexists false
              isplitr
              · ipureintro; rfl
              iframe err
              simp only [Bool.false_eq_true, ↓reduceIte]
              ipureintro; exact ⟨[], by rw [hrec.1, List.append_nil], by simp⟩
            iunfold decUe at Hue
            icases Hue with ⟨(%hn | #Ht | #Hn), -⟩
            · cases hn
            · ihave #Ht' := Ht
              iunfold errIsTerm at Ht'
              ihave #Hq := Ht' $$ %ueof %hueofp
              wp_apply Hq $$ [] as %b2 -
              (try wp_auto)
              cases b2
              · iexists true
                isplitr
                · ipureintro; rfl
                iframe err
                simp only [↓reduceIte]
                ipureintro; exact fun hs => absurd hs hfr
              · iexists false
                isplitr
                · ipureintro; rfl
                iframe err
                simp only [Bool.false_eq_true, ↓reduceIte]
                ipureintro; exact ⟨[], by rw [hrec.1, List.append_nil], by simp⟩
            · iunfold notUeof at Hn
              icases Hn with ⟨#Hn1, #Ht⟩
              ihave #Hq := Hn1 $$ %ueof Hueof
              wp_apply Hq $$ [] as %b2 %hb2
              subst hb2
              (try wp_auto)
              iexists true
              isplitr
              · ipureintro; rfl
              iframe err
              simp only [↓reduceIte]
              ipureintro; exact fun hs => absurd hs hfr
          · iunfold notUeof at Hn
            icases Hn with ⟨#Hn1, #Ht⟩
            ihave #Hq := Hn1 $$ %ueof Hueof
            wp_apply Hq $$ [] as %b2 %hb2
            subst hb2
            (try wp_auto)
            iexists true
            isplitr
            · ipureintro; rfl
            iframe err
            simp only [↓reduceIte]
            ipureintro; exact fun _ hno => hIoW _ hio (hno.mono (fun _ h => h.elim))
      iintro ⟨%b, %hv, err, Hb⟩
      subst hv
      cases b
      · -- the end of the WAL: `true`
        simp only [Bool.false_eq_true, ↓reduceIte]
        icases Hb with %hrecs
        (try wp_auto)
        unsaved_putbackP
        (try wp_auto)
        wp_apply Hclz $$ [Hclo] as %e3 -
        · iexact Hclo
        (try wp_auto)
        have h1 : ∃ rest, (walDecodeFiles walCodec (lay.segs.map segImg) 0#32).recs = acc ++ rest ∧
            ∀ y ∈ rest.head?, y.typ = 0#64 := by
          rw [← hbs, ← rdRest_start]; exact hrecs
        have hbl := unsaved_blank walCodec_ok hU habs hid.1 hid.2.1 hf0 h1 hacc
        iapply HΦ
        iframe Hp Hperm Hu
        isplitl [HN Hsf Hcl]
        · unfold walAreaRes; iexists N, h, cl, Wn; iframe
          ipureintro; exact ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2⟩
        iexists o
        iframe HQ
        isplitr
        · ipureintro
          intro _
          refine ⟨rfl, ?_⟩
          obtain ⟨dc, rfl, hdc'⟩ : ∃ dc, o = some dc ∧ walDurLe dc d := by
            cases o with
            | none => exact absurd hle (by simp [walOptLe])
            | some dc => exact ⟨dc, rfl, hle⟩
          exact ⟨dc, rfl, by rw [hdc'.1]; exact hbl⟩
        isplitr
        · ipureintro; exact fun _ _ => Or.inl ⟨rfl, rfl⟩
        isplitr
        · ileft; ipureintro; rintro ⟨h | h, -⟩ <;> simp at h
        ileft; ipureintro; exact fun hb => by cases hb
      · -- the decoder's error: `false`
        simp only [↓reduceIte]
        icases Hb with %hbad
        (try wp_auto)
        unsaved_putbackP
        (try wp_auto)
        wp_apply Hclz $$ [Hclo] as %e3 -
        · iexact Hclo
        (try wp_auto)
        unsaved_false hbad, (fun _ _ he => by cases he)
    -- the body: `err == nil`
    dsimp only
    (try wp_auto)
    iunfold decPost at Hpost
    iunfold decPostB at Hpost
    icases Hpost with ⟨⟨%k, Hk, Hm⟩ | ⟨%hio, -, -⟩ | ⟨%k, %sx, %offx, %cx, %hgf, -⟩, #Hans, -⟩
    rotate_left
    · exact absurd hio hIoN
    · exact absurd hgf.2 (stopErr_ne_nil hnn.1 hnn.2 sx)
    generalize hgd : goDecode walCodec (List.map (fun x => x.bs) fsD) off c = gd
    rcases gd with ⟨rd, fs', off', c'⟩ | ⟨sx, fs', off', c'⟩
    rotate_left
    · icases Hm with ⟨%hst, -, -⟩
      exact absurd hst.1 (stopErr_ne_nil hnn.1 hnn.2 sx)
    icases Hm with ⟨%hokd, Hr, Hdec⟩
    simp only [_root_.decide_true, ↓reduceIte]
    (try wp_auto)
    have hdec0 : ¬ (rd.typ = crcType ∧ crcRecBad c' rd) → RecDec U rd := fun hnc =>
      (hR0 rd (vsLoop_ok hL hgd hnc).1).1
    -- (F12 (D1)) on a soft blank WAL the record is one of `Create`'s while `acc` is shorter, an entry after
    have hrdS : UnsSoft walCodec Mr d lay →
        (acc.length < (recsOf walCodec Mr d.metadata []).length → rd ∈ recsOf walCodec Mr d.metadata []) ∧
        ((recsOf walCodec Mr d.metadata []).length ≤ acc.length → rd.typ = entryType) := fun hs => by
      obtain ⟨Y, hYe, hrec, hst⟩ := hR0S hs
      by_cases hcb : rd.typ = crcType ∧ crcRecBad c' rd
      · exfalso
        have h1 := (rdRest_crcRec hgd hcb).2
        rw [← hL.stop] at h1
        rcases hst with h | h <;> rw [h1] at h <;> simp [WalStop.unexpectedEOF] at h
      · obtain ⟨-, hL'⟩ := vsLoop_ok hL hgd hcb
        have h2 := hL'.recs.symm.trans hrec
        rw [List.append_assoc, List.singleton_append] at h2
        obtain ⟨m1, m2⟩ := mem_of_append_cons h2
        exact ⟨m1, fun hl => hYe rd (m2 hl)⟩
    have hrdT : UnsSoft walCodec Mr d lay → rd.typ ≠ crcType →
        rd.typ = metadataType ∨ rd.typ = snapshotType ∨ rd.typ = entryType := fun hs hnc => by
      obtain ⟨m1, m2⟩ := hrdS hs
      by_cases hl : acc.length < (recsOf walCodec Mr d.metadata []).length
      · rcases fresh_typ (C := walCodec) (Mr := Mr) d.metadata rd (m1 hl) with h | h | h
        · exact absurd h hnc
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (m2 (by omega)))
    have hent' : UnsSoft walCodec Mr d lay → ent = true →
        (recsOf walCodec Mr d.metadata []).length ≤ (acc ++ [rd]).length := fun hs he => by
      have := hent hs he
      simp only [List.length_append, List.length_singleton]; omega
    -- (U1) on an untouched WAL at a tail not torn, a record the reader accepts is `Create`'s or an entry record
    have hUmem : ¬ TailTorn walCodec Mr d lay → walNzH d.H = [] → ¬ (rd.typ = crcType ∧ crcRecBad c' rd) →
        rd.typ = crcType ∨ rd.typ = metadataType ∨ rd.typ = snapshotType ∨ rd.typ = entryType :=
      fun hnt hH hnc => untRecs_typ (hUR hnt hH) (vsLoop_ok hL hgd hnc).1
    have hentE' : ent = true → ∃ x ∈ acc ++ [rd], x.typ = entryType := fun h => by
      obtain ⟨x, hx, hxt⟩ := hentE h
      exact ⟨x, List.mem_append_left _ hx, hxt⟩
    -- `rec.GetType() == CrcType` (the fork's 200aead): a CRC record is checked first
    wp_apply wp_GetType $$ Hr as Hr
    wp_if_destruct
    · -- CrcType
      have hT : rd.typ = crcType := Hif
      have hn0 : rd.typ ≠ entryType := by rw [hT]; simp [crcType, entryType]
      have hrc : rdCrc c' rd = rd.crc := by simp [rdCrc, hT]
      have hstep : ∀ (cz : w32), cz = c' → ¬ crcRecBad cz rd →
          VsLoop walCodec (rdRest walCodec (fs.map (·.bs)) 0 0#32) (acc ++ [rd])
            ((fsD.drop k).map (·.bs)) off' rd.crc ∧ FilesAt walCodec ((fsD.drop k).map (·.bs)) off' rd.crc ∧
          LaterOk walCodec ((fsD.drop k).map (·.bs)) ∧ fsD.drop k = fs.drop (kD + k) := by
        intro cz hcz hb
        subst hcz
        obtain ⟨-, hL', hFA', hLO', hkD'⟩ :=
          vse_step_ne0 walCodec_ok hL hFAi hLOi hkD hgd hokd.2 (fun h => hb h.2) (by rw [hT]; simp [crcType])
        rw [hrc] at hL' hFA'
        exact ⟨hL', hFA', hLO', hkD'⟩
      have hacc' : UnsAcc U ((acc ++ [rd]).map (fun r => (r.typ, r.data))) := by
        rw [List.map_append]
        have h2 : rd.typ ≠ stateType := by rw [hT]; simp [crcType, stateType]
        have h3 : rd.typ ≠ snapDropType := by rw [hT]; simp [crcType, snapDropType]
        have h4 : rd.typ ≠ snapshotType := by rw [hT]; simp [crcType, snapshotType]
        exact hacc.snoc h2 h3 (fun h => absurd h h4)
      have hnc0 : c' = 0#32 → ¬ (rd.typ = crcType ∧ crcRecBad c' rd) := fun hz h => h.2.1 hz
      wp_apply wp_LastCRC dec IoE eof (fsD.drop k) off' c' true $$ Hdec as Hdec
      wp_if_destruct
      · -- the chain's CRC is zero: not checked
        have hnc := hnc0 rfl
        obtain ⟨hL', hFA', hLO', hkD'⟩ := hstep _ rfl (fun h => h.1 rfl)
        wp_apply wp_GetCrc $$ Hr as Hr
        wp_apply wp_UpdateCRC dec IoE eof (fsD.drop k) off' _ rd.crc true $$ [Hdec] as Hdec
        · iframe Hdec Hcrc
        (try wp_auto)
        unsaved_entries rd.crc
        unsaved_crc_switch
      · -- checked
        ihave #Hde2 := Hde
        iunfold decEnv at Hde2
        icases Hde2 with ⟨-, -, #Hfmt, -, -, #Heof2, -, -, -, ⟨%ecm, #Hcm, #Hcmok, #Hcmnot, -, #Hcmt, -⟩, -⟩
        ihave %heofT := decEnv_eof_target _ _ _ $$ Hde
        wp_apply wp_Validate rcp rd c' ecm eof heofT $$ [Hr] as %verr ⟨Hr, Hv⟩
        · iframe Hr; iframe #
        icases Hv with (⟨%hv1, %hv2⟩ | ⟨%hne, %ei, %hei, -, -, -⟩)
        · subst hv1
          have hnc : ¬ (rd.typ = crcType ∧ crcRecBad c' rd) := fun h => h.2.2 hv2
          obtain ⟨hL', hFA', hLO', hkD'⟩ := hstep _ rfl (fun h => h.2 hv2)
          (try wp_auto)
          wp_apply wp_GetCrc $$ Hr as Hr
          wp_apply wp_UpdateCRC dec IoE eof (fsD.drop k) off' _ rd.crc true $$ [Hdec] as Hdec
          · iframe Hdec Hcrc
          (try wp_auto)
          unsaved_entries rd.crc
          unsaved_crc_switch
        · -- a CRC mismatch: `ErrCRCMismatch`, every file closed
          subst hei
          (try wp_auto)
          ihave #HeX := wal.walInit_ErrCRCMismatch $$ Hw
          ihave #Herrs_HeX : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
          · iPkgInit
          ihave #HeX_ok := wal.errVar_ok _ $$ Herrs_HeX HeX
          icases HeX_ok with ⟨%eX, #HeX, -, #HeXt, -⟩
          unsaved_close (fun hsS => by
            have hb : crcRecBad c' rd := ⟨by assumption, hne⟩
            have hs := (rdRest_crcRec hgd ⟨hT, hb⟩).2
            rw [← hL.stop] at hs
            obtain ⟨-, -, -, hst⟩ := hR0S hsS
            rcases hst with h | h <;> rw [hs] at h <;> simp [WalStop.unexpectedEOF] at h), (fun _ _ he => by cases he)
    have hn3 : rd.typ ≠ crcType := Hif
    have hnc : ¬ (rd.typ = crcType ∧ crcRecBad c' rd) := fun h => hn3 h.1
    (try wp_auto)
    -- `entries && rec.GetType() != EntryType`: a record after an entry record
    unsaved_entries c'
    wp_apply wp_GetType $$ Hr as Hr
    wp_if_destruct
    · -- EntryType
      have hT : rd.typ = entryType := Hif
      obtain ⟨-, hL', hFA', hLO', hkD'⟩ :=
        vse_step_ne0 walCodec_ok hL hFAi hLOi hkD hgd hokd.2 hnc (by rw [hT]; simp [entryType, snapshotType, metadataType])
      ihave Hleft := leftS_merge fs fsD kD k hkD $$ [Hleft Hk]
      · iframe
      (try wp_auto)
      wp_for_post
      wp_apply (wp_Decode walCodec dec rcp IoE eof ueof (fsD.drop k) off' c' rfl)
        $$ [Hdec Hr] as %e' Hpost
      · iframe Hdec Hde; iapply ownRec_any $$ Hr
      iframe
      iexists acc ++ [rd], fsD.drop k, kD + k, off', c', e', true
      rw [rdCrc_ne hn3] at hL' hFA'
      iframe
      ipureintro
      refine ⟨hL', hFA', hLO', hkD', ?_, fun hs _ => ?_,
        fun _ => ⟨rd, List.mem_append_right _ (List.mem_singleton_self rd), hT⟩⟩
      rotate_left
      · obtain ⟨m1, -⟩ := hrdS hs
        by_cases hl : acc.length < (recsOf walCodec Mr d.metadata []).length
        · exfalso
          rcases fresh_typ (C := walCodec) (Mr := Mr) d.metadata rd (m1 hl) with h | h | h <;> rw [hT] at h <;>
            simp [entryType, crcType, metadataType, snapshotType] at h
        · simp only [List.length_append, List.length_singleton]; omega
      rw [List.map_append]
      refine hacc.snoc ?_ ?_ ?_ <;> simp [hT, entryType, stateType, snapshotType, snapDropType]
    have hn0 : rd.typ ≠ entryType := Hif
    wp_if_destruct
    · -- SnapDropType (`case StateType, SnapDropType`, R3-38): `false`
      first
        | unsaved_close (fun hs => by
            rcases hrdT hs (by rw [Hif]; simp [snapDropType, crcType]) with h | h | h <;> rw [Hif] at h <;>
              simp [snapDropType, metadataType, snapshotType, entryType] at h), (fun hnt hH _ => by
            rcases hUmem hnt hH hnc with h | h | h | h <;> rw [Hif] at h <;>
              simp [snapDropType, crcType, metadataType, snapshotType, entryType] at h)
        | (wp_pures; unsaved_close (fun hs => by
            rcases hrdT hs (by rw [Hif]; simp [snapDropType, crcType]) with h | h | h <;> rw [Hif] at h <;>
              simp [snapDropType, metadataType, snapshotType, entryType] at h), (fun hnt hH _ => by
            rcases hUmem hnt hH hnc with h | h | h | h <;> rw [Hif] at h <;>
              simp [snapDropType, crcType, metadataType, snapshotType, entryType] at h))
    have hnd : rd.typ ≠ snapDropType := Hif
    wp_if_destruct
    · -- StateType: `false`
      unsaved_close (fun hs => by
        rcases hrdT hs (by rw [Hif]; simp [stateType, crcType]) with h | h | h <;> rw [Hif] at h <;>
          simp [stateType, metadataType, snapshotType, entryType] at h), (fun hnt hH _ => by
        rcases hUmem hnt hH hnc with h | h | h | h <;> rw [Hif] at h <;>
          simp [stateType, crcType, metadataType, snapshotType, entryType] at h)
    have hn2 : rd.typ ≠ stateType := Hif
    wp_if_destruct
    · -- SnapshotType
      have hT : rd.typ = snapshotType := Hif
      obtain ⟨p, hp⟩ := (hdec0 hnc).2.2.1 hT
      unfold ownRec
      icases Hr with ⟨%v, Hlv, Htv, Hcv, Hdv⟩
      (try wp_auto)
      wp_apply wp_UnmarshalSnap hUs snap_ptr v.Data' _ rd.data p hp $$ [snap Hdv] as ⟨Hdv, #Hsn⟩
      · iframe
      wp_apply wp_SnapIndex snap_ptr p $$ Hsn
      (try wp_auto)
      wp_if_destruct
      rotate_left
      · -- a snapshot above index 0: `false`
        unsaved_close (fun hs => absurd (by
          obtain ⟨m1, m2⟩ := hrdS hs
          by_cases hl : acc.length < (recsOf walCodec Mr d.metadata []).length
          · exact (fresh_unsAcc (C := walCodec) (Mr := Mr) hU d.metadata (rd.typ, rd.data)
              (List.mem_map_of_mem (f := fun r => (r.typ, r.data)) (m1 hl))).2 hT p hp
          · exfalso; have h := m2 (by omega); rw [hT] at h; simp [snapshotType, entryType] at h) Hif), (fun hnt hH _ => by
          rcases untRecs_mem (hUR hnt hH) (vsLoop_ok hL hgd hnc).1 with hm | hm
          · exact absurd ((fresh_unsAcc (C := walCodec) (Mr := Mr) hU d.metadata (rd.typ, rd.data)
              (List.mem_map_of_mem (f := fun r => (r.typ, r.data)) hm)).2 hT p hp) Hif
          · exact hn0 hm)
      have hp0 : p.1 = W64 0 := Hif
      obtain ⟨-, hL', hFA', hLO', hkD'⟩ :=
        vse_step_ne0 walCodec_ok hL hFAi hLOi hkD hgd hokd.2 hnc (by rw [hT]; simp [entryType, snapshotType, metadataType])
      ihave Hleft := leftS_merge fs fsD kD k hkD $$ [Hleft Hk]
      · iframe
      (try wp_auto)
      wp_for_post
      wp_apply (wp_Decode walCodec dec rcp IoE eof ueof (fsD.drop k) off' c' rfl)
        $$ [Hdec Hlv] as %e' Hpost
      · iframe Hdec Hde; unfold ownRecAny; iexists v; iexact Hlv
      iframe
      iexists acc ++ [rd], fsD.drop k, kD + k, off', c', e', ent
      rw [rdCrc_ne hn3] at hL' hFA'
      iframe
      ipureintro
      refine ⟨hL', hFA', hLO', hkD', ?_, hent', hentE'⟩
      rw [List.map_append]
      refine hacc.snoc hn2 hnd (fun _ p' hp' => ?_)
      rw [hp] at hp'
      cases hp'
      exact hp0
    have hn1 : rd.typ ≠ snapshotType := Hif
    wp_if_destruct
    · -- MetadataType
      have hT : rd.typ = metadataType := Hif
      obtain ⟨-, hL', hFA', hLO', hkD'⟩ :=
        vse_step_ne0 walCodec_ok hL hFAi hLOi hkD hgd hokd.2 hnc (by rw [hT]; simp [entryType, snapshotType, metadataType])
      ihave Hleft := leftS_merge fs fsD kD k hkD $$ [Hleft Hk]
      · iframe
      (try wp_auto)
      wp_for_post
      wp_apply (wp_Decode walCodec dec rcp IoE eof ueof (fsD.drop k) off' c' rfl)
        $$ [Hdec Hr] as %e' Hpost
      · iframe Hdec Hde; iapply ownRec_any $$ Hr
      iframe
      iexists acc ++ [rd], fsD.drop k, kD + k, off', c', e', ent
      rw [rdCrc_ne hn3] at hL' hFA'
      iframe
      ipureintro
      refine ⟨hL', hFA', hLO', hkD', ?_, hent', hentE'⟩
      rw [List.map_append]
      exact hacc.snoc hn2 hnd (fun h => absurd h hn1)
    have hnm : rd.typ ≠ metadataType := Hif
    wp_if_destruct
    · -- CrcType: checked above
      exfalso; exact hn3 Hif
    · -- another type (`Type` 0, a torn tail's): `unexpected block type`, every file closed
      (try wp_auto)
      wp_apply wp_GetType $$ Hr as Hr
      (try wp_auto)
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      wp_apply wp_Errorf _ _ [interface.mkOk go.int64 #rd.typ] [] ?wf $$ [Hasl] as %e1 #He1
      case wf => errargs_wf
      · iframe
        try simp only [BigSepL.bigSepL_nil]
        iempintro
      unsaved_close (fun hs => by
        rcases hrdT hs hn3 with h | h | h
        · exact absurd h hnm
        · exact absurd h hn1
        · exact absurd h hn0), (fun _ _ he => by cases he)

end proof

end EtcdGrove
end Perennial

end
