/-
The backend's stop protocol (`backend.go`'s `run` and `Close`): the channels `stopc` and `donec`
as broadcast channels (Perennial's `Chan/Idioms/Broadcast`, stated at `HasLC.hasLC`, so this
lives beside `isBackend` rather than in it: `isStopChans`). Lean-first (no Rocq counterpart).

- `Close`, with the clients' whole open token `bOpen γ 1` (the opn half and the close right
  `γ.cls`), takes from the stop invariant the right to close `stopc` (`Pending`, with `γ.sdn`
  at `false`), deposits the close right and the clients' opn half, marks `γ.sdn` as `true`
  (persistent: `stopQ`, what `stopc`'s closing broadcasts), and closes `stopc`. A second `Close`
  has no close right (all of `γ.cls` is in the invariant).
- `run`, having received from the closed `stopc` (`stopQ`: the invariant left `Pending`), swaps
  its exclusive `runTok` for the clients' half, which with its own quarter and the batch lock's
  makes the whole open token for `CommitAndStop`; it then closes `donec` (broadcasting
  nothing), on which `Close` waits.
-/
module

public import Perennial.Golang.Theory.Chan.Idioms.Broadcast
public import Perennial.Ghost.SavedProp
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.TrackedLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend

section preds
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- What closing `stopc` broadcasts: the stop invariant left its first state. -/
def stopQ (γ : BNames) : IProp GF := dghostVar γ.sdn DFrac.discard true

instance stopQ_persistent (γ : BNames) : Persistent (stopQ (GF := GF) γ) := by
  unfold stopQ; infer_instance

/-- The `run` goroutine's token, exchanged for the clients' half of the open token. -/
def runTok (γ : BNames) : IProp GF := ghostVar γ.stk 1 ()

instance runTok_timeless (γ : BNames) : Timeless (runTok (GF := GF) γ) := by
  unfold runTok; infer_instance

/-- (2026-11-04, the restart plan's R2b-3d stage 3) **The request `Close`'s caller made of the stop's
commit**: some `X ⇒ Y` (`commitReq`, as any commit takes from its caller: the snapshot window's
`commitReq_freeze`, `commitReq_true` for none) with `X`, and half of the saved proposition `γ.rq` at
`Y` (`Close` keeps the other half: `donec`'s escrow gives `Y` back under it).

(D11 (b) layer 2, ruling (b), ledger 2026-12-11 "the backend's commit chain", the stop-path amendment) With the
backend at the request's held resources `Pkh Sv` (`isBackendS`): the request is served by the hook of the stop's
commit, whose contract is the backend's at its own `Pkh Sv`, so the request names its backend, as mvcc's `bkReq`
does. It formalizes the developer's invariant that the stop's commit runs the same pre-commit hook, in the same
lock session, as any commit (`CommitAndStop`: `lock(); commit(true); Unlock()`, batch_tx.go:368-372). -/
def stopReq (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (Pr : GMap GoString BktData → IProp GF) :
    IProp GF :=
  iprop(∃ (Pkh Sv : IProp GF) (Hk : Data → IProp GF) (X Y : IProp GF), X ∗ commitReq γ P Pk Pkh Sv b X Y Pr Hk ∗
    isBackendS γ P W Pk Pkh Sv b Pr Hk ∗
    savedPropOwn γ.rq (DFrac.own (1 : Qp).half) Y)

/-- The stop invariant: before `Close`, the right to close `stopc` (and the request's saved
proposition, both halves, at `True`); after, the close right, and the clients' half of the open
token with the caller's request (`stopReq`), until `run` takes them (leaving its token). -/
def stopInv (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (sc : GoChan) (γsc : ChanNames)
    (Pr : GMap GoString BktData → IProp GF) : IProp GF :=
  iprop(inv (bN.@"stop")
    iprop((ownBroadcastChan sc γsc (stopQ γ) .Pending ∗ dghostVar γ.sdn (DFrac.own 1) false ∗
        savedPropOwn γ.rq (DFrac.own (1 : Qp).half) iprop(True) ∗
        savedPropOwn γ.rq (DFrac.own (1 : Qp).half) iprop(True)) ∨
     (ghostVar γ.cls (1 : Qp).half () ∗
       ((dghostVar γ.opn (DFrac.own (1 : Qp).half) false ∗ stopReq γ P W Pk b Pr) ∨ runTok γ))))

instance stopInv_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (sc : GoChan)
    (γsc : ChanNames) (Pr : GMap GoString BktData → IProp GF) : Persistent (stopInv (GF := GF) γ P W Pk b sc γsc Pr) := by
  unfold stopInv; infer_instance

/-- (2026-11-04, R2b-3c) **What closing `donec` announces: the stop's escrow** (persistent; until then
`True`): bbolt's database as the stopped batch transaction left it, with the lock's ghost shares
and client resources `W ∗ Pk` (`bDBOut`, R2b-3c part 2), or `Close`'s half of the close right once
it took them. `run` allocates it as it closes `donec`. -/
def bDoneEscX (γ : BNames) (O : IProp GF) : IProp GF :=
  inv (bN.@"dbesc") iprop((O ∗
      -- (2026-11-04, R2b-3d stage 3) the request's result, under its saved proposition's half
      ∃ Y : IProp GF, savedPropOwn γ.rq (DFrac.own (1 : Qp).half) Y ∗ Y) ∨
    ghostVar γ.cls (1 : Qp).half ())

instance bDoneEscX_persistent (γ : BNames) (O : IProp GF) : Persistent (bDoneEscX (GF := GF) γ O) := by
  unfold bDoneEscX; infer_instance

/-- The stop's escrow (plain): `bDoneEscX` at `bDBOut`. (G1, 2026-11-28: the body moved to `bDoneEscX`, over its
content, so that the crash mode's `bDoneEscM` is the same invariant at `bDBOutM`.) -/
def bDoneEsc (γ : BNames) (P : BParams) (W Pk : IProp GF) : IProp GF :=
  bDoneEscX γ (bDBOut γ P W Pk)

instance bDoneEsc_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF) :
    Persistent (bDoneEsc (GF := GF) γ P W Pk) := by
  unfold bDoneEsc; infer_instance

/-- (G1 (β)) **The stop's escrow at the mode tag `t`** (`bDoneEsc` at `none`: `bDBOutM_none`). -/
def bDoneEscM (γ : BNames) (P : BParams) (W Pk : IProp GF) (t : Option Fs.Ino) : IProp GF :=
  bDoneEscX γ (bDBOutM γ P W Pk t)

instance bDoneEscM_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF) (t : Option Fs.Ino) :
    Persistent (bDoneEscM (GF := GF) γ P W Pk t) := by
  unfold bDoneEscM; infer_instance

/-- The stop channels of the backend `b`, with their ghost names (R2b-3c part 2: at the parameters
and the batch lock's client resources of `isBackend`, which `donec`'s escrow returns). -/
def isStopChansAt (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (sc dc : GoChan)
    (γsc γdc : ChanNames) (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(bF go!"stopc" b ↦□ sc ∗ bF go!"donec" b ↦□ dc ∗
    ownBroadcastChan sc γsc (stopQ γ) .Unknown ∗ ownBroadcastChan dc γdc (bDoneEsc γ P W Pk) .Unknown ∗
    stopInv γ P W Pk b sc γsc Pr)

instance isStopChansAt_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (sc dc : GoChan) (γsc γdc : ChanNames) (Pr : GMap GoString BktData → IProp GF) :
    Persistent (isStopChansAt (GF := GF) γ P W Pk b sc dc γsc γdc Pr) := by
  unfold isStopChansAt stopInv; infer_instance

/-- (G1 (β)) **The stop channels at the mode tag `t`, with the tag** (what `run`, generic in the tag, takes; the
plain `isStopChansAt` is the same at `none` without the tag). -/
def isStopChansAtM (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (sc dc : GoChan)
    (γsc γdc : ChanNames) (t : Option Fs.Ino) (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    IProp GF :=
  iprop(bF go!"stopc" b ↦□ sc ∗ bF go!"donec" b ↦□ dc ∗
    ownBroadcastChan sc γsc (stopQ γ) .Unknown ∗ ownBroadcastChan dc γdc (bDoneEscM γ P W Pk t) .Unknown ∗
    stopInv γ P W Pk b sc γsc Pr ∗ bModeTag γ t)

instance isStopChansAtM_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (sc dc : GoChan) (γsc γdc : ChanNames) (t : Option Fs.Ino) (Pr : GMap GoString BktData → IProp GF) :
    Persistent (isStopChansAtM (GF := GF) γ P W Pk b sc dc γsc γdc t Pr) := by
  unfold isStopChansAtM stopInv; infer_instance

/-- (G1 (β)) The plain stop escrow is the one at the tag `none` (`bDBOutM_none`). -/
theorem bDoneEsc_eq_none (γ : BNames) (P : BParams) (W Pk : IProp GF) :
    bDoneEsc (GF := GF) γ P W Pk = bDoneEscM γ P W Pk none := rfl

/-- (G1 (β)) A plain backend's stop channels, with its tag `none`, are its tagged ones at `none`. -/
theorem isStopChansAtM_none (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (sc dc : GoChan)
    (γsc γdc : ChanNames) (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isStopChansAt (GF := GF) γ P W Pk b sc dc γsc γdc Pr ∗ bModeTag γ none ⊢
      isStopChansAtM γ P W Pk b sc dc γsc γdc none Pr := by
  unfold isStopChansAt isStopChansAtM
  rw [bDoneEsc_eq_none]
  iintro ⟨⟨#H1, #H2, #H3, #H4, #H5⟩, #Ht⟩
  iframe H1 H2 H3 H4 H5 Ht

/-- (G1 (β)) The pending end of a plain backend's `donec`, at the tag `none`. -/
theorem ownDonePending_none (γ : BNames) (P : BParams) (W Pk : IProp GF) (dc : GoChan) (γdc : ChanNames) :
    ownBroadcastChan (GF := GF) dc γdc (bDoneEsc γ P W Pk) .Pending ⊢
      ownBroadcastChan dc γdc (bDoneEscM γ P W Pk none) .Pending := by
  rw [bDoneEsc_eq_none]

/-- (G1 (β)) **The stop channels of the backend `b` at the mode tag `t`**. -/
def isStopChansM (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Option Fs.Ino)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(∃ (sc dc : GoChan) (γsc γdc : ChanNames), isStopChansAtM γ P W Pk b sc dc γsc γdc t Pr)

instance isStopChansM_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Option Fs.Ino)
    (Pr : GMap GoString BktData → IProp GF) :
    Persistent (isStopChansM (GF := GF) γ P W Pk b t Pr) := by
  unfold isStopChansM; infer_instance

/-- The stop channels of the backend `b` (persistent; `New` gives it with `isBackend γ P W Pk b`): (G1 (β)) a
plain backend's, at the tag `none`, so that `Close` gives back the plain file (`bClosedM … none`, `bClosed`). -/
abbrev isStopChans (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) : IProp GF :=
  isStopChansM γ P W Pk b none Pr

/-- (#92 landing 2b-1) **The stop channels hold the tag's file fact** (`bModeTag`'s `tagIno`). -/
theorem isStopChansM_tag (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Option Fs.Ino)
    (Pr : GMap GoString BktData → IProp GF) :
    isStopChansM γ P W Pk b t Pr ⊢ tagIno γ.db t := by
  unfold isStopChansM isStopChansAtM bModeTag
  iintro ⟨%sc, %dc, %γsc, %γdc, -, -, -, -, -, %gm, %gc, %gt, %gk, %gic, %gout, -, -, Ht⟩
  iexact Ht

/-- (G1 (β)) **What `Close` gives back at the mode tag `t`**: the plain file (`bClosed`: its inode holds a
database with the data `D`), or in crash mode the database's inode `i0` only (K-20, option (a) decided by
etcd-grove-03): the durable file (bbolt's `fileHoldsMDurC`, W5) stays in the commit invariant's stopped side
(`cmtBodyK`), where a crash after `Close` finds it; whoever holds the invariant's token takes it out. (T1, B4-R R4
point 3, 2026-12-05) In crash mode with `Close`'s commit witness `recClosed γ`, which the take needs
(`cmtKc_take`); so it is over the backend's names `γ`, no longer its database's `γ.db`. (B1, H7-D10e 2026-12-09)
The witness at the data `D` (`recClosedAt γ D`): the file `Close` left in the invariant holds `D` (`cmtKc_takeAt`). -/
def bClosedM (γ : BNames) : Option Fs.Ino → Data → IProp GF
  | none, D => bClosed γ.db D
  | some i0, D => iprop(tagIno γ.db (some i0) ∗ recClosedAt γ D)

/-- (T1, 2026-12-05) **`Close`'s commit witness at the mode tag `t`** (persistent): nothing for a plain backend,
`recClosed γ` in crash mode. -/
def recClosedM (γ : BNames) : Option Fs.Ino → IProp GF
  | none => iprop(True)
  | some _ => recClosed γ

instance recClosedM_persistent (γ : BNames) (t : Option Fs.Ino) : Persistent (recClosedM (GF := GF) γ t) := by
  cases t <;> unfold recClosedM <;> infer_instance

/-- What `Close` gives back holds its commit witness. -/
theorem bClosedM_recClosedM (γ : BNames) (t : Option Fs.Ino) (D : Data) :
    bClosedM (GF := GF) γ t D ⊢ bClosedM γ t D ∗ recClosedM γ t := by
  cases t with
  | none =>
    unfold bClosedM recClosedM
    iintro H
    iframe H
  | some i0 =>
    simp only [bClosedM, recClosedM]
    iintro ⟨Hi, #Hrc⟩
    isplitl [Hi]
    · isplitl [Hi]
      · iexact Hi
      · iexact Hrc
    · iapply recClosed_of_at γ D $$ Hrc

/-- (B1, H7-D10e 2026-12-09) **`Close`'s commit witness at the data it closed** (persistent): nothing for a plain
backend, `recClosedAt γ D` in crash mode. -/
def recClosedAtM (γ : BNames) : Option Fs.Ino → Data → IProp GF
  | none, _ => iprop(True)
  | some _, D => recClosedAt γ D

instance recClosedAtM_persistent (γ : BNames) (t : Option Fs.Ino) (D : Data) :
    Persistent (recClosedAtM (GF := GF) γ t D) := by
  cases t <;> unfold recClosedAtM <;> infer_instance

/-- (B1) What `Close` gives back holds its commit witness at the data it closed. -/
theorem bClosedM_recClosedAtM (γ : BNames) (t : Option Fs.Ino) (D : Data) :
    bClosedM (GF := GF) γ t D ⊢ bClosedM γ t D ∗ recClosedAtM γ t D := by
  cases t with
  | none =>
    unfold bClosedM recClosedAtM
    iintro H
    iframe H
  | some i0 =>
    simp only [bClosedM, recClosedAtM]
    iintro ⟨Hi, #Hrc⟩
    isplitl [Hi]
    · iframe Hi Hrc
    · iexact Hrc

/-- (B1) The witness at the data gives the witness. -/
theorem recClosedM_of_at (γ : BNames) (t : Option Fs.Ino) (D : Data) :
    recClosedAtM (GF := GF) γ t D ⊢ recClosedM γ t := by
  cases t with
  | none =>
    unfold recClosedAtM recClosedM
    iintro -
    itrivial
  | some i0 =>
    simp only [recClosedAtM, recClosedM]
    iapply recClosed_of_at γ D

/-- (2026-11-04, R2b-3c part 2) **The backend `b` with its stop channels, at some client resources**
(persistent): what `Close` takes besides the open token, the batch lock's resources `W ∗ Pk`
hidden. A client that only closes the backend (the snapshot path's old backend) keeps this; one that
needs what `Close` gives back (`bStopView`) keeps its own `W`, `Pk`. -/
def isStopChansE (γ : BNames) (P : BParams) (b : Loc) : IProp GF :=
  -- (I-B; D67 lead 14, G1) at the batch lock's installed `Pr`, whatever it is
  iprop(∃ (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF), isBackend γ P W Pk b Pr ∗ isStopChans γ P W Pk b Pr)

instance isStopChansE_persistent (γ : BNames) (P : BParams) (b : Loc) :
    Persistent (isStopChansE (GF := GF) γ P b) := by
  unfold isStopChansE; infer_instance

/-- `isStopChansE` from a backend and its stop channels. -/
theorem isStopChansE_intro (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isBackend (GF := GF) γ P W Pk b Pr ∗ isStopChans γ P W Pk b Pr ⊢ isStopChansE γ P b := by
  unfold isStopChansE
  iintro ⟨#Hb, #Hs⟩
  iexists W, Pk, Pr
  iframe #

/-- (2026-11-04, R2b-3c part 2) **What `Close` hands back of the stopped batch lock, at the file's data
`D`**: its client resources `W ∗ Pk`, and its ghost shares at `D` -- the readers' view quarter
with the safe-range buckets' deleted entries `X` it lacks (`viewAtD`, with the lock's half of `X`,
`dlsOwn`) and the lock's halves of the hook's own keys (`hkOwn`), the tracked buckets (`rbOwn`)
and the compaction keys' values (`fkdOwn`) (the `lean` merge, 2026-11-06: over the backend's
`fkdOwn`/`dlsOwn` in place of F2's `pvHalf`/`ckHalf`; 2026-11-07, the stop image: `viewAtD` in
place of `viewAt` and some `dlsOwn`, the agreement the stop's commit has, `dlVd_of_dlsOk`): what
`backend.Snapshot.spec`'s observation takes (with, as its post, a reader's bound of the compaction
keys' flag, `fkRd`), so that a client's own halves (by agreement) and its observation of `W ∗ Pk`
tell what `D` holds (mvcc's `mvccImage_stop.law`).

(A6.2 of `auth-schema-srv`, 2026-11-17) The stopped lock's `rbOwn` is a client-shaped quarter of every tracked
bucket's `γ.rbk` element, claimed buckets included, and carries no claim token (the lock never holds one).
**Forbidden future laws** (decided by etcd-grove-03, the second review of the claim Scope): (i) an exclusivity
law between a claimed resource (`rbOwnInR`, `rbPartR`, `rbRd`, `rbClaimToks`) and a `γ.rbk` share (e.g.
`rbOwnInR γ {n} r ∗ rbPart γ {n} r' ⊢ False`, or "claimed ⇒ no `rbPart`/`rbOwn` of `n`"); (ii) a reader law or
axiom taking `rbOwnIn` (or a `γ.rbk` share at flag `false`) without `bOpen` or a held read lock; (iii) anything
that re-opens a closed backend under the same ghost names while this share may be held;
(iv) a law updating a bucket's `γ.rbk` element (contents or flag) from client-shaped shares plus the claim
invariant or a token (`rbClaimToks`) without `rbSide` (the batch lock's side): after `Close` the stale lock quarter, a
client quarter and the invariant's half make a whole element (delta review of the A6.2 forms, MINOR 1). Each would make this
share, harmless today, unsound (`notes/auth-schema-srv-a1-soundness.md`, "A6.2"). K-c (2026-11-19): a claimed
part also holds ⅛ of its buckets' `γ.rbk` elements; the list as amended in `rbOwnInR`'s docstring governs (that
⅛ is a client-held share for (iv), and no law may derive a claimed bucket's idleness from it). -/
def bStopView (γ : BNames) (P : BParams) (W Pk : IProp GF) (D : Data) : IProp GF :=
  iprop(W ∗ Pk ∗
    (∃ X : GMap (GoString × GoString) GoString, viewAtD γ P (sData P D) X ∗ dlsOwn γ X) ∗
    hkOwn γ (hkData P D) ∗ rbOwn γ (rbData P D) ∗ fkdOwn γ (fkVals D) ∗
    -- (2026-11-04, R2b-3d stage 3) a reader's lower bound of the compaction keys' flag at `D`
    -- (`fkRd`: in a store that does not compact, no compaction key, `txn.kvWriter_noCmp`)
    ∃ R : RBuf, fkRd γ P (D, R))

/-- The stopped lock's ghost shares at `C` are `bStopView`'s. -/
theorem bStopG_view (γ : BNames) (P : BParams) (W Pk : IProp GF) (C : Data) :
    bStopG (GF := GF) γ P C ∗ W ∗ Pk ⊢ bStopView γ P W Pk C := by
  unfold bStopG trkHalf bStopView viewAtD hkOwn
  iintro ⟨⟨⟨%L, %X, Hv, %Hdl, Hdls⟩, ⟨Hhk, Hrb⟩, Hfkd, Hfk⟩, HW, HPk⟩
  ihave Hrb := rbSide_rbOwn γ P _ $$ Hrb
  iframe HW HPk Hhk Hrb Hfkd Hfk
  iexists X
  iframe Hdls
  iexists L
  iframe Hv
  ipureintro; exact Hdl

/-- `Close`'s step: the right to close `stopc`, for the clients' whole open token, depositing the
caller's request `X ⇒ Y` (`stopReq`, R2b-3d stage 3) and keeping half of its result's saved
proposition. -/
theorem stop_take (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (b : Loc) (sc : GoChan) (γsc : ChanNames)
    (Pr : GMap GoString BktData → IProp GF) (X Y : IProp GF) {Hk : Data → IProp GF} :
    stopInv (GF := GF) γ P W Pk b sc γsc Pr ∗ bOpen γ 1 ∗ X ∗ commitReq γ P Pk Pkh Sv b X Y Pr Hk ∗
      isBackendS γ P W Pk Pkh Sv b Pr Hk ∗ £ 1 ⊢
      |={⊤}=> ▷ ownBroadcastChan sc γsc (stopQ γ) .Pending ∗ stopQ γ ∗
        -- (2026-11-04, R2b-3c) half the close right, `Close`'s claim on `donec`'s escrow
        ghostVar γ.cls (1 : Qp).half () ∗ savedPropOwn γ.rq (DFrac.own (1 : Qp).half) Y := by
  iintro ⟨#Hinv, Ho, HX, #Hreq, #HbS, Hlc⟩
  unfold bOpen
  icases Ho with ⟨Ho, Hcls⟩
  unfold stopInv
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑(bN.@"stop")) $$ Hlc Hi with Hi
  icases Hi with (⟨Hpend, Hsdn, Hrq1, Hrq2⟩ | ⟨Hcls', -⟩)
  · imod dghostVar_update true γ.sdn false $$ Hsdn with Hsdn
    imod dghostVar_persist γ.sdn 1 true $$ Hsdn with #Hsdn
    imod saved_prop_update_halves Y γ.rq iprop(True) iprop(True) $$ Hrq1 Hrq2 with ⟨Hrq1, Hrq2⟩
    ihave ⟨Hcls, Hclaim⟩ : iprop(ghostVar γ.cls (1 : Qp).half () ∗ ghostVar γ.cls (1 : Qp).half ())
      $$ [Hcls]
    · iapply ghostVar_split γ.cls () (1 : Qp).half (1 : Qp).half
      rw [Qp.half_add_half]; iexact Hcls
    imod Hclose $$ [Hcls Ho HX Hrq1] with -
    · inext
      iright
      iframe Hcls
      ileft
      iframe Ho
      unfold stopReq
      iexists Pkh, Sv, Hk, X, Y
      iframe HX Hreq HbS Hrq1
    imodintro
    iframe Hpend Hclaim Hrq2
    unfold stopQ
    iexact Hsdn
  · icombine Hcls Hcls' gives % ⟨Hv, -⟩
    exfalso
    revert Hv
    grind

/-- `run`'s step: once `stopc` closed, the clients' half of the open token, with `Close`'s caller's
request (`stopReq`, R2b-3d stage 3), for its token. -/
theorem stop_get (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (sc : GoChan) (γsc : ChanNames)
    (Pr : GMap GoString BktData → IProp GF) :
    stopInv (GF := GF) γ P W Pk b sc γsc Pr ∗ stopQ γ ∗ runTok γ ∗ £ 1 ⊢
      |={⊤}=> dghostVar γ.opn (DFrac.own (1 : Qp).half) false ∗ stopReq γ P W Pk b Pr := by
  iintro ⟨#Hinv, #Hq, Ht, Hlc⟩
  unfold stopInv
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑(bN.@"stop")) $$ Hlc Hi with Hi
  icases Hi with (⟨-, Hsdn, -⟩ | ⟨Hcls, (⟨Ho, Hrq⟩ | Ht')⟩)
  · unfold stopQ
    icombine Hsdn Hq gives %Hc
    exact absurd Hc.2 (by decide)
  · imod Hclose $$ [Hcls Ht] with -
    · inext
      iright
      iframe Hcls
      iright
      iexact Ht
    imodintro
    iframe Ho Hrq
  · unfold runTok
    icombine Ht Ht' gives % ⟨Hv, -⟩
    exfalso
    revert Hv
    grind

/-- (2026-11-04, R2b-3c) **`Close` takes bbolt's database out of `donec`'s escrow**, with its half
of the close right (`stop_take`'s): the other alternative would make three halves, the stop
invariant keeping one once `stopc` closed (`stopQ`). -/
theorem bDoneEscX_take (γ : BNames) (P : BParams) (W Pk : IProp GF) (O : IProp GF) (b : Loc) (sc : GoChan)
    (γsc : ChanNames) (Pr : GMap GoString BktData → IProp GF) :
    ⊢ bDoneEscX (GF := GF) γ O -∗ stopInv γ P W Pk b sc γsc Pr -∗ stopQ γ -∗
      ghostVar γ.cls (1 : Qp).half () -∗ £ 1 -∗ £ 1 ={⊤}=∗
      O ∗ ∃ Y : IProp GF, savedPropOwn γ.rq (DFrac.own (1 : Qp).half) Y ∗ Y := by
  iintro #Hesc #Hinv #Hq Hclaim Hlc1 Hlc2
  iunfold bDoneEscX at Hesc
  iinv Hesc with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑(bN.@"dbesc")) $$ Hlc1 Hi with Hi
  icases Hi with (Hout | Hcl2)
  rotate_left
  · unfold stopInv
    iinv Hinv with Hs Hsclose
    imod lc_fupd_elim_later (E := (⊤ \ ↑(bN.@"dbesc")) \ ↑(bN.@"stop")) $$ Hlc2 Hs with Hs
    icases Hs with (⟨-, Hsdn, -⟩ | ⟨Hcl3, -⟩)
    · iexfalso
      unfold stopQ
      icombine Hsdn Hq gives %Hc
      exact absurd Hc.2 (by decide)
    · iexfalso
      icombine Hclaim Hcl2 as H12
      icombine H12 Hcl3 gives % ⟨Hv, -⟩
      exfalso; revert Hv; grind
  imod Hclose $$ [Hclaim] with -
  · inext; iright; iexact Hclaim
  imodintro
  iexact Hout

/-- (2026-11-04, R2b-3c) **`Close` takes bbolt's database out of `donec`'s escrow**, with its half
of the close right (`stop_take`'s): the other alternative would make three halves, the stop
invariant keeping one once `stopc` closed (`stopQ`). -/
theorem bDoneEsc_take (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (sc : GoChan)
    (γsc : ChanNames) (Pr : GMap GoString BktData → IProp GF) :
    ⊢ bDoneEsc (GF := GF) γ P W Pk -∗ stopInv γ P W Pk b sc γsc Pr -∗ stopQ γ -∗
      ghostVar γ.cls (1 : Qp).half () -∗ £ 1 -∗ £ 1 ={⊤}=∗
      bDBOut γ P W Pk ∗ ∃ Y : IProp GF, savedPropOwn γ.rq (DFrac.own (1 : Qp).half) Y ∗ Y :=
  bDoneEscX_take γ P W Pk (bDBOut γ P W Pk) b sc γsc Pr

end preds

end backend
end EtcdGrove
end Perennial
