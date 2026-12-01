/-
# `persist`'s write: `durable.Write`'s atomic updates over the file's invariant (2026-11-22)

`notes/kvraft-part.md`, "`persist`" (decision C). `kd_writeAU` is the first atomic update `durable.Write`
takes, over the replica's file invariant (`kdFileInvK`), for the image `M`, with what the writer holds
(`kdWriter ph.fl S o`, under `dmu`) and the pending batch, if any (`kdPendIn`):

* at the rename, the file enters the write's window: `cur` is `M`'s encoding, `alt` the old contents.
  The old contents hold `S`. The new ones hold `S` too (`pb = none`) or the batch's state `S2`, whose
  *enter* (`readyEnter`, with its saved results) moves into the invariant;
* at the directory's sync (`durWriteSync`, with the crash token and a later credit), the window
  closes. A batch in the invariant moves there with the caller's `nodeRunning`: the durable state
  moves to `S2`, the batch entered (`readyEnterAt_live`) or cut further (`readyEnterAt_cut`), and the
  move's results are left at `γb` (`kdPendOut`). The writer then holds `kdWriter ph.fl S' (some M)`.

(2026-11-29, #66) The pending batch is at a write point (`readyEnterAt`), and the write completes it
or cuts it (`KdMove`): `run` writes a `Ready` as several images (`saveReady`), each a write here.
-/
module

public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.DefsLaws
public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.SplitPlan
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.lib.durable.Write

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions] [KdStor GF]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

attribute [local instance] kdStorageModel

/-- The durable state after a write with the pending batch `pb`. -/
def pbTarget (S : RaftState) : Option (GName × RaftState × Qp) → RaftState
  | none => S
  | some (_, S2, _) => S2

/-- The share of `nodeRunning` the writer gets back after a write with the pending batch `pb`: its
own `q`, or the batch's (which waited in the file's invariant). -/
def pbQ (q : Qp) : Option (GName × RaftState × Qp) → Qp
  | none => q
  | some (_, _, q') => q'

/-- The pending batch as the writer's variable records it, `γr` the name of its record's saved
proposition (`KdWv`). -/
def pbW (γr : GName) : Option (GName × RaftState × Qp) → Option (GName × RaftState × Qp × GName)
  | none => none
  | some (γb, S2, q') => some (γb, S2, q', γr)

/-- **The pending batch a write takes**: nothing, or a batch at a write point `wp` whose cut is `S`,
moved by the write to `S2` (`KdMove`), the share `q'` of `nodeRunning` that waits with it (raft's
crash laws need it), and the move's results' saved proposition at `γb`. -/
def kdPendIn (γ : KdNames) (id : w64) (n : NodeH) (S : RaftState) :
    Option (GName × RaftState × Qp) → IProp GF
  | none => iprop(emp)
  | some (γb, S2, q') => iprop(∃ (st st' : NodeDriverState) (ms : List QMsg) (wp : WritePt)
        (mv : KdMove),
      readyEnterAt n γ.r.cluster kdRaftN id st st' ms wp ∗ nodeRunning n γ.r.cluster kdRaftN q' ∗
      savedPropOwn γb DFrac.discard (kdMoveRes γ id n st st' ms mv) ∗
      ⌜st.cutState st' wp = S ∧ kdMoveTo st st' mv = S2 ∧ kdMoveOk γ.r.cluster st st' wp mv⌝)

/-- The record a pending batch leaves in the file's invariant (`kdBatchRec`), at the writer's node. -/
def kdPendRec (γ : KdNames) (id : w64) (x : CrashNames) (n : NodeH) (S : RaftState) :
    Option (GName × RaftState × Qp) → IProp GF
  | none => iprop(emp)
  | some (γb, S2, q') => kdBatchRec γ id x S S2 q' γb n

/-- The writer's `nodeRunning` kept through a write with no pending batch. -/
def kdRunKeep (γ : KdNames) (n : NodeH) (q : Qp) : Option (GName × RaftState × Qp) → IProp GF
  | none => nodeRunning n γ.r.cluster kdRaftN q
  | some _ => iprop(emp)

/-- **What a write leaves of the pending batch**: its results, saved at `γb` (the writer takes them back, `kd_pend_prep`). -/
def kdPendOut : Option (GName × RaftState × Qp) → IProp GF
  | none => iprop(emp)
  | some (γb, _, _) => iprop(∃ R : IProp GF, savedPropOwn γb DFrac.discard R ∗ R)

/-- The encoding of a file `openStorage` accepts, which holds `S`, holds `S`. -/
theorem fileHolds_some (γ : KdNames) (S : RaftState) (M : StorFile) (hM : KdFileOk M)
    (hS : StorageHolds S (kdContents (some M))) :
    kdSnapCert (GF := GF) γ M.snap ⊢ fileHolds γ S (some (encStor M)) := by
  iintro #Hcert
  iunfold fileHolds
  iexists some M
  isplitr
  · ipureintro; exact ⟨rfl, fun f hf => by cases hf; exact hM, hS⟩
  iintro %f %hf
  cases hf
  iexact Hcert

/-- **`durable.Write`'s first atomic update for `persist`** (see the file header). The rename's update
has no crash token: on the invariant's crashed side it moves only `durSt` and the writer, dropping the
pending batch; the sync's (`durWriteSync`, with the token) refutes that side. The batch's record names
its node existentially (`kdFileState`); the writer recognizes it by the saved proposition it allocates
at the rename (`γr`), which costs the sync a second later credit. -/
theorem kd_writeAU (γ : KdNames) (id : w64) (n : NodeH) (ph : KdDmuNames) (q : Qp) (S : RaftState)
    (o : Option StorFile) (M : StorFile) (pb : Option (GName × RaftState × Qp)) (Ψ0 : IProp GF)
    (hM : KdFileOk M) (hS : StorageHolds (pbTarget S pb) (kdContents (some M))) :
    ⊢ kdFileInvK γ id ph.fl -∗ nodeArm n γ.r.cluster ph.fl.x -∗ kdWriter ph.fl S o -∗ £ 1 -∗ £ 1 -∗
      kdRunKeep γ n q pb -∗ kdSnapCert γ M.snap -∗ kdPendIn γ id n S pb -∗
      (kdWriter ph.fl (pbTarget S pb) (some M) -∗ nodeRunning n γ.r.cluster kdRaftN (pbQ q pb) -∗
        kdPendOut pb -∗ Ψ0) -∗
      AU <{ ∃∃ s : DurFs.DurSt, DurFs.durSt (GF := GF) ph.fl.γd s }> @ DurFs.durAuMask, ∅
        <{ DurFs.durSt (GF := GF) ph.fl.γd ⟨some (encStor M), some s.cur⟩,
           COMM DurFs.durWriteSync (GF := GF) ph.fl.γd Ψ0 }> := by
  iintro #Hinv #Harm Hwr Hlc Hlc' Hrun #Hcert Hpend HK
  iauintro
  unfold atomic_acc
  iunfold kdFileInvK at Hinv
  imod inv_acc (E := DurFs.durAuMask) (kdRepN_sub_durAu id) $$ Hinv with ⟨Hi, Hclose⟩
  iunfold kdFileBody at Hi
  imod later_exists_except0 $$ Hi with ⟨%S0, Hi⟩
  imod later_exists_except0 $$ Hi with ⟨%s0, Hi⟩
  imod later_exists_except0 $$ Hi with ⟨%pb0, Hi⟩
  icases Hi with ⟨Hds, Hwv, Hb⟩
  imod Hds
  imod Hwv
  iunfold kdWriter at Hwr
  ihave %Hag := ghostVar_agree ph.fl.wr _ _ _ _ $$ Hwr Hwv
  simp only [Prod.mk.injEq] at Hag
  obtain ⟨rfl, rfl, rfl⟩ := Hag
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ DurFs.durAuMask \ ↑(kdRepN .@ uint.nat id) from
    Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists ⟨kdFileVal o, none⟩
  iframe Hds
  isplit
  · -- abort: nothing changed
    iintro Hds
    imod Hclose2 with -
    imod Hclose $$ [Hds Hwv Hb] with -
    · inext
      iunfold kdFileBody
      iexists S, ⟨kdFileVal o, none⟩, none
      iframe Hds Hwv Hb
    imodintro
    iunfold kdWriter
    iframe
  -- the rename: the write's window opens, the pending batch moves into the invariant (or, on the
  -- crashed side, is dropped)
  iintro Hds
  imod Hclose2 with -
  imod saved_prop_alloc (GF := GF) (kdPendRec γ id ph.fl.x n S pb) DFrac.discard DFrac.valid_discard
    with ⟨%γr, #Hsr⟩
  imod ghostVar_update_halves ((S, ⟨some (encStor M), some (kdFileVal o)⟩, pbW γr pb) : KdWv) ph.fl.wr
    _ _ $$ Hwr Hwv with ⟨Hwr, Hwv⟩
  ihave Hb' : iprop(▷ ((raftState γ.r.cluster id S ∗
      kdFileState γ id ph.fl.x S ⟨some (encStor M), some (kdFileVal o)⟩ (pbW γr pb)) ∨
      crashed ∗ token ph.fl.tk)) $$ [Hb Hpend]
  · icases later_or.1 $$ Hb with (Hb | Hb)
    · inext
      ileft
      icases Hb with ⟨HrS, Hfs⟩
      iunfold kdFileState at Hfs
      icases Hfs with ⟨Hfh, -⟩
      iframe HrS
      iunfold kdFileState
      isplitl [Hfh]
      · iexact Hfh
      cases pb with
      | none =>
        simp only [pbW]
        rw [show pbTarget S none = S from rfl] at hS
        iapply fileHolds_some γ S M hM hS $$ Hcert
      | some p =>
        obtain ⟨γb, S2, q'⟩ := p
        simp only [pbW]
        rw [show pbTarget S (some (γb, S2, q')) = S2 from rfl] at hS
        iunfold kdPendIn at Hpend
        icases Hpend with ⟨%st, %st', %ms, %wp, %mv, Henter, Hrun', #Hsv, %Hst⟩
        iexists n
        isplitl [Henter Hrun']
        · iunfold kdBatchRec
          iexists st, st', ms, wp, mv
          iframe Harm Henter Hrun' Hsv
          ipureintro; exact Hst
        isplitr
        · iunfold kdPendRec at Hsr
          iexact Hsr
        iapply fileHolds_some γ S2 M hM hS $$ Hcert
    · inext
      iright
      iexact Hb
  imod Hclose $$ [Hds Hwv Hb'] with -
  · inext
    iunfold kdFileBody
    iexists S, ⟨some (encStor M), some (kdFileVal o)⟩, pbW γr pb
    iframe Hds Hwv Hb'
  imodintro
  -- the directory's sync: the window closes, the batch is entered
  iintro Hnc
  iauintro
  unfold atomic_acc
  imod inv_acc (E := DurFs.durAuMask) (kdRepN_sub_durAu id) $$ Hinv with ⟨Hi, Hclose⟩
  iunfold kdFileBody at Hi
  imod later_exists_except0 $$ Hi with ⟨%S0, Hi⟩
  imod later_exists_except0 $$ Hi with ⟨%s0, Hi⟩
  imod later_exists_except0 $$ Hi with ⟨%pb0, Hi⟩
  icases Hi with ⟨Hds, Hwv, Hb⟩
  imod Hds
  imod Hwv
  ihave %Hag := ghostVar_agree ph.fl.wr _ _ _ _ $$ Hwr Hwv
  simp only [Prod.mk.injEq] at Hag
  obtain ⟨rfl, rfl, rfl⟩ := Hag
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  icases Hb with ⟨HrS, Hfs⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ DurFs.durAuMask \ ↑(kdRepN .@ uint.nat id) from
    Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists ⟨some (encStor M), some (kdFileVal o)⟩
  iframe Hds
  isplit
  · -- abort
    iintro Hds
    imod Hclose2 with -
    imod Hclose $$ [HrS Hds Hwv Hfs] with -
    · inext
      iunfold kdFileBody
      iexists S, ⟨some (encStor M), some (kdFileVal o)⟩, pbW γr pb
      iframe Hds Hwv
      ileft
      iframe
    imodintro
    iframe
  iintro Hds
  imod Hclose2 with -
  ihave Hb : iprop(▷ (raftState γ.r.cluster id S ∗
      kdFileState γ id ph.fl.x S ⟨some (encStor M), some (kdFileVal o)⟩ (pbW γr pb))) $$ [HrS Hfs]
  · iframe
  imod lc_fupd_elim_later $$ Hlc Hb with ⟨HrS, Hfs⟩
  iunfold kdFileState at Hfs
  cases pb with
  | none =>
    simp only [pbW]
    icases Hfs with ⟨-, Hfh⟩
    imod ghostVar_update_halves ((S, ⟨some (encStor M), none⟩, none) : KdWv) ph.fl.wr _ _
      $$ Hwr Hwv with ⟨Hwr, Hwv⟩
    imod Hclose $$ [HrS Hds Hwv Hfh] with -
    · inext
      iunfold kdFileBody
      iexists S, ⟨some (encStor M), none⟩, none
      iframe Hds Hwv
      ileft
      iframe HrS
      iunfold kdFileState
      isplitl [Hfh]
      · iexact Hfh
      ipureintro; rfl
    imodintro
    iframe Hnc
    iunfold kdRunKeep at Hrun
    rw [show pbQ q none = q from rfl]
    iapply HK $$ [Hwr] Hrun []
    · iunfold kdWriter
      rw [show kdFileVal (some M) = some (encStor M) from rfl, show pbTarget S none = S from rfl]
      iexact Hwr
    · iunfold kdPendOut; iempintro
  | some p =>
    obtain ⟨γb, S2, q'⟩ := p
    simp only [pbW]
    icases Hfs with ⟨-, %n', Hrec, #Hsr', Hfh⟩
    -- the record is the writer's: its saved proposition agrees with the one allocated at the rename
    iunfold kdPendRec at Hsr
    ihave #Heq := saved_prop_agree γr DFrac.discard DFrac.discard _ _ $$ Hsr' Hsr
    ihave Hrec' : ▷ kdBatchRec γ id ph.fl.x S S2 q' γb n $$ [Hrec]
    · inext
      ihave Hiff := internalEq_iff _ _ $$ Heq
      icases Hiff with ⟨Hiff, -⟩
      iapply Hiff $$ Hrec
    imod lc_fupd_elim_later $$ Hlc' Hrec' with Hrec
    iunfold kdBatchRec at Hrec
    icases Hrec with ⟨%st, %st', %ms, %wp, %mv, -, Henter, Hrun', #Hsv, %Hst⟩
    obtain ⟨Hst1, Hst2, Hmv⟩ := Hst
    ihave HrS : raftState γ.r.cluster id (st.cutState st' wp) $$ [HrS]
    · rw [Hst1]; iexact HrS
    -- the move: the batch entered, or cut further
    ihave Hmove : iprop(|={DurFs.durAuMask \ ↑(kdRepN .@ uint.nat id)}=> notCrashed ∗
        raftState γ.r.cluster id S2 ∗ nodeRunning n γ.r.cluster kdRaftN q' ∗
        kdMoveRes γ id n st st' ms mv) $$ [Henter Hnc HrS Hrun']
    · cases mv with
      | live =>
        imod readyEnterAt_live n γ.r.cluster kdRaftN id st st' ms wp _ q' (kdRaftN_sub_durAu id)
          $$ Henter Hnc [$HrS $Hrun'] with ⟨Hnc, HrS, Hrun', Hdrv, Hmsgs⟩
        imodintro
        simp only [kdMoveTo] at Hst2
        rw [← Hst2]
        iframe Hnc HrS Hrun'
        simp only [kdMoveRes, kdBatchRes]
        iframe Hdrv Hmsgs
      | cut wp' =>
        obtain ⟨Hc, Hle⟩ := Hmv
        ihave Hcut : iprop(|={DurFs.durAuMask \ ↑(kdRepN .@ uint.nat id)}=> notCrashed ∗
            readyEnterAt n γ.r.cluster kdRaftN id st st' ms wp' ∗
            raftState γ.r.cluster id (st.cutState st' wp') ∗ nodeRunning n γ.r.cluster kdRaftN q')
          $$ [Henter Hnc HrS Hrun']
        · rcases Hc with Hc | ⟨Hbl, Hc⟩
          · iapply readyEnterAt_cut n γ.r.cluster kdRaftN id st st' ms wp wp' _ q' (kdRaftN_sub_durAu id)
              Hc Hle $$ Henter Hnc [$HrS $Hrun']
          · iapply readyEnterAt_cutLag n γ.r.cluster kdRaftN id st st' ms wp wp' _ q'
              (kdRaftN_sub_durAu id) Hbl Hc Hle $$ Henter Hnc [$HrS $Hrun']
        imod Hcut with ⟨Hnc, Hent', HrS, Hrun'⟩
        imodintro
        simp only [kdMoveTo] at Hst2
        rw [← Hst2]
        iframe Hnc HrS Hrun'
        simp only [kdMoveRes]
        iexact Hent'
    imod Hmove with ⟨Hnc, HrS, Hrun', Hres⟩
    imod ghostVar_update_halves ((S2, ⟨some (encStor M), none⟩, none) : KdWv) ph.fl.wr _ _
      $$ Hwr Hwv with ⟨Hwr, Hwv⟩
    imod Hclose $$ [HrS Hds Hwv Hfh] with -
    · inext
      iunfold kdFileBody
      iexists S2, ⟨some (encStor M), none⟩, none
      iframe Hds Hwv
      ileft
      iframe HrS
      iunfold kdFileState
      isplitl [Hfh]
      · iexact Hfh
      ipureintro; rfl
    imodintro
    iframe Hnc
    rw [show pbQ q (some (γb, S2, q')) = q' from rfl]
    iapply HK $$ [Hwr] Hrun' [Hres]
    · iunfold kdWriter
      rw [show kdFileVal (some M) = some (encStor M) from rfl,
        show pbTarget S (some (γb, S2, q')) = S2 from rfl]
      iexact Hwr
    · iunfold kdPendOut
      iexists kdMoveRes γ id n st st' ms mv
      iframe Hsv Hres

/-- (2026-11-29, #66) **What `run` holds of its `Ready`'s batch between its writes** (`KdWst`): the batch
at its write point, or, past its enter, its results. -/
def kdWstR (γ : KdNames) (id : w64) (n : NodeH) (st st' : NodeDriverState) (ms : List QMsg) :
    KdWst → IProp GF
  | .at wp => readyEnterAt n γ.r.cluster kdRaftN id st st' ms wp
  | .done => kdBatchRes γ id n st' ms

/-- (2026-11-29, #66) **A write's pending batch, from `run`'s state `w` and the write's move to `w'`**
(`KdStepOk`): what `kd_writeAU` takes, and how `run` gets its state at `w'` back from what the write
leaves (the move's results, by the saved proposition's agreement, with a later credit). -/
theorem kd_pend_prep (γ : KdNames) (id : w64) (n : NodeH) (st st' : NodeDriverState) (ms : List QMsg)
    (w w' : KdWst) (mv : Option KdMove) (q : Qp) (E : CoPset) (Hbl : γ.r.cluster.bootLen = 0)
    (Hstep : KdStepOk st st' w mv w') :
    ⊢ kdWstR (GF := GF) γ id n st st' ms w -∗ nodeRunning n γ.r.cluster kdRaftN q ==∗
      ∃ pb : Option (GName × RaftState × Qp), kdRunKeep γ n q pb ∗
        ⌜pbQ q pb = q ∧ pbTarget (w.S st st') pb = w'.S st st'⌝ ∗ kdPendIn γ id n (w.S st st') pb ∗
        (kdPendOut pb -∗ £ 1 ={E}=∗ kdWstR γ id n st st' ms w') := by
  iintro Hw Hrun
  cases mv with
  | none =>
    cases Hstep
    imodintro
    iexists none
    isplitl [Hrun]
    · iunfold kdRunKeep; iexact Hrun
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · iunfold kdPendIn; iempintro
    iintro - -
    imodintro; iexact Hw
  | some mv =>
    cases w with
    | done => cases mv <;> exact (Hstep : False).elim
    | «at» wp =>
      imod saved_prop_alloc (GF := GF) (kdMoveRes γ id n st st' ms mv) DFrac.discard DFrac.valid_discard
        with ⟨%γb, #Hsv⟩
      have Hto : kdMoveTo st st' mv = w'.S st st' := by
        cases mv with
        | live => cases Hstep; rfl
        | cut wp' => obtain ⟨-, -, rfl⟩ := Hstep; rfl
      have Hok : kdMoveOk γ.r.cluster st st' wp mv := by
        cases mv with
        | live => trivial
        | cut wp' =>
          obtain ⟨h1, h2, -⟩ := Hstep
          exact ⟨h1.elim Or.inl (fun h => Or.inr ⟨Hbl, h⟩), h2⟩
      imodintro
      iexists some (γb, w'.S st st', q)
      isplitr
      · iunfold kdRunKeep; iempintro
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      isplitl [Hw Hrun]
      · iunfold kdPendIn
        iexists st, st', ms, wp, mv
        iunfold kdWstR at Hw
        iframe Hw Hrun Hsv
        ipureintro; exact ⟨rfl, Hto, Hok⟩
      iintro Hout Hlc
      iunfold kdPendOut at Hout
      icases Hout with ⟨%R, #HsvR, HR⟩
      ihave #Heq := saved_prop_agree γb DFrac.discard DFrac.discard _ _ $$ HsvR Hsv
      ihave HA : ▷ kdMoveRes γ id n st st' ms mv $$ [HR]
      · inext
        ihave Hiff := internalEq_iff _ _ $$ Heq
        icases Hiff with ⟨Hiff, -⟩
        iapply Hiff $$ HR
      imod lc_fupd_elim_later $$ Hlc HA with HA
      imodintro
      cases mv with
      | live => cases Hstep; iunfold kdWstR; iunfold kdMoveRes at HA; iexact HA
      | cut wp' => obtain ⟨-, -, rfl⟩ := Hstep; iunfold kdWstR; iunfold kdMoveRes at HA; iexact HA

/-- (2026-11-29, #66) **One of `run`'s writes**: `durable.Write` of the image `I`, from `run`'s state `w`
to `w'` by a move the plan allows (`KdStepOk`; `I` holds the state at `w'`), with three later credits. -/
theorem wp_kd_write (wp_Write : github_com.mit_pdos.etcd_grove.examples.lib.durable.Write.spec (GF := GF) (hG := hG))
    (γ : KdNames) (id : w64) (n : NodeH) (ph : KdDmuNames) (st st' : NodeDriverState) (ms : List QMsg)
    (w w' : KdWst) (mv : Option KdMove) (q qc : Qp) (I : StorFile) (o : Option StorFile)
    (Hbl : γ.r.cluster.bootLen = 0) (Hstep : KdStepOk st st' w mv w') (hI : KdFileOk I)
    (hS : StorageHolds (w'.S st st') (kdContents (some I)))
    (Hdf : ph.fl.df.Ok) (Hdl : (encStor I).length < 2 ^ 63) :
    ⊢ ∀ Φ : val → IProp GF,
      isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.durable -∗
      Fs.osInv -∗ Fs.osSharedInv ph.fl.fR -∗ DurFs.durInv ph.fl.γd ph.fl.df -∗
      DurFs.durHandle ph.fl.γd ph.fl.df ph.fl.fR -∗ Fs.osCallPerm (Fs.callKey ph.fl.fR ph.fl.df.d) qc -∗
      kdFileInvK γ id ph.fl -∗ nodeArm n γ.r.cluster ph.fl.x -∗ kdWriter ph.fl (w.S st st') o -∗
      £ 1 -∗ £ 1 -∗ £ 1 -∗ nodeRunning n γ.r.cluster kdRaftN q -∗ kdSnapCert γ I.snap -∗
      kdWstR γ id n st st' ms w -∗
      (DurFs.durHandle ph.fl.γd ph.fl.df ph.fl.fR -∗ Fs.osCallPerm (Fs.callKey ph.fl.fR ph.fl.df.d) qc -∗
        kdWriter ph.fl (w'.S st st') (some I) -∗ nodeRunning n γ.r.cluster kdRaftN q -∗
        kdWstR γ id n st st' ms w' -∗ Φ #()) -∗
      WP (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.durable.Write)) (Val #ph.fl.df.name))
        (Val #(encStor I))) {{ Φ }} := by
  iintro %Φ #Hdur #Hos #HosS #Hdi Hdh Hcpm #HfInv #Harm Hwr Hlc1 Hlc2 Hlc3 Hrun #Hcert Hw HΦ
  imod kd_pend_prep γ id n st st' ms w w' mv q ⊤ Hbl Hstep $$ Hw Hrun
    with ⟨%pb, Hkeep, %Hpb, Hpend, Hpost⟩
  obtain ⟨HpbQ, HpbT⟩ := Hpb
  iapply wp_fupd
  iapply (wp_Write ph.fl.γd ph.fl.df ph.fl.fR qc (encStor I) Hdf Hdl)
    $$ %(fun v => iprop(|={⊤}=> Φ v)) Hdur Hos HosS Hdi Hdh Hcpm
  iapply kd_writeAU γ id n ph q (w.S st st') o I pb _ hI (by rw [HpbT]; exact hS)
    $$ HfInv Harm Hwr Hlc1 Hlc2 Hkeep Hcert Hpend
  iintro Hwr Hrun Hout Hdh Hcpm
  rw [HpbQ, HpbT]
  imod Hpost $$ Hout Hlc3 with Hw
  imodintro
  iapply HΦ $$ Hdh Hcpm Hwr Hrun Hw

end lemmas

end kvraft
end EtcdGrove
end Perennial
