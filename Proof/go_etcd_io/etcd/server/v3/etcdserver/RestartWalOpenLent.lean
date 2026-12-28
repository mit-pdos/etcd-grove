/-
(B4-R R16, 2026-12-06, `notes/etcd-crash-b4r-r4.md`, R13's call table) **`openWALFromSnapshot`'s WAL calls before the
drop record, over the lent rows**: `wal.Open` (the loop's open, `Code/…/etcdserver/chunk0.lean` `:3302`), `w.ReadAll()`
(`:3313`) and `wal.Repair` (the torn arm, after `Close`), with the WAL's durable state lent by `srvFilesLent` in place
of owned. Each client's update opens the lent rows inside the call's step (with the token the callee's spec hands it),
reads the WAL row at a phase `o` whose rows hold the WAL, and closes the rows at the same phase: `Repair` with the state
unchanged, `Open` and `ReadAll` with the WAL's `unl` raised to `walOpenPos` at the open's snapshot (their specs' only
change to the state, bookkeeping: no part of `walInv` reads `unl`, `walInvBody_unl`). The lens `walRowUnl` is R9's
`walRowAt` with an `unl`-updating put-back and a pure fact `P` of the state read (for the restart's rows, at
`⟨.files dr, b⟩`: `walFilesFactsC` at the phase's history, `cut = pur = 0`, none of which reads `unl`:
`srvRowsT_unl`). `ReadAll`'s premise (monotone commits, and the newest snapshot pair `s` or a torn incarnation) is
from `P` (`hP`) and from the caller (`⌜…⌝ ∨ walTornI`, persistent). The plain specs are unchanged; the lent forms
are proved from them. Defs tier (the callee specs hypotheses); not linked yet.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Open
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__ReadAll
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Repair

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
open Fs WalEnc WalFs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The rows of phase `o` hold the WAL** at the incarnation `iw`, of a state with the pure fact `P`, and take it
back at the same phase with any `unl` (`walRowAt` with an `unl`-updating put-back: `Open`'s and `ReadAll`'s updates
raise it, `Repair`'s keeps it). -/
def walRowUnl {Ph : Type} (RowsT : Ph → IProp GF) (a : WalA GF) (iw : Nat) (P : WalDur → Prop) (o : Ph) : Prop :=
  RowsT o ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    iprop(∃ d : WalDur, WalFs.walDiskAtI a.dir iw d ∗ ⌜P d⌝ ∗
      (∀ u : Nat, WalFs.walDiskAtI a.dir iw { d with unl := u } -∗ RowsT o)))

/-- **The restart's WAL row at `.files dr` gives the lens**: the kept files' facts (`walFilesFactsC` at the phase's
history, nothing purged) read no `unl`; named, synced and the crash token carried. -/
theorem srvWalRowT_unl (id : w64) (B : SrvRowsB GF) (dr : Bool) :
    walRowUnl (srvWalRowT id B) B.a B.iw
      (fun d => walFilesFactsC id B.cid B.σ (if dr then walRestartHist B.Hs else B.Hs) d ∧ d.cut = 0 ∧ d.pur = 0)
      (.files dr) := by
  letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
  unfold walRowUnl
  simp only [srvWalRowT, walFilesK]
  iintro ⟨⟨%d, Hd, Hn, Hsy, %hf⟩, Htok⟩
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact hf
  iintro %u Hd
  iframe Htok
  iexists { d with unl := u }
  iframe Hd Hn Hsy
  ipureintro; exact hf

/-- **The restart's rows at `⟨.files dr, b⟩` give the lens** (`srvWalRowT_unl`; the backend row untouched). -/
theorem srvRowsT_unl (id : w64) (B : SrvRowsB GF) (KT : IProp GF)
    (KB : GName → backend.Data → backend.Data → IProp GF) (dr : Bool) (b : BkPh) :
    walRowUnl (srvRowsT id B KT KB) B.a B.iw
      (fun d => walFilesFactsC id B.cid B.σ (if dr then walRestartHist B.Hs else B.Hs) d ∧ d.cut = 0 ∧ d.pur = 0)
      ⟨.files dr, b⟩ := by
  have h := srvWalRowT_unl id B dr
  letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
  unfold walRowUnl at h ⊢
  unfold srvRowsT
  iintro ⟨Hw, Hb⟩
  ihave ⟨%d, Hd, %hd, Hback⟩ := h $$ Hw
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact hd
  iintro %u Hd
  ihave Hw := Hback $$ %u Hd
  isplitl [Hw]
  · iexact Hw
  · iexact Hb

/-- **The kept files' commits are monotone in the WAL's own history** (`walFilesFactsC` has them at the server's
read `walSrvHist d.H`, which only unwraps entries: `walCommitMono_of_mapE`): `ReadAll`'s premise from the rows. -/
theorem walFilesFactsC_commitMono {id cid : w64} {σ : StorContents} {Hs : WalHist} {d : WalDur}
    (h : walFilesFactsC id cid σ Hs d) : walCommitMono (d.H.map WalOpG.toM) := by
  apply walCommitMono_of_mapE walEntUnwrap
  have h1 := h.1
  unfold walSrvHist at h1
  rw [h1]
  exact h.2.2.2.1

/-- **The crash-aware update the lent rows give `wal.Open`** at a phase `o` whose rows hold the WAL (`walRowUnl`):
built given the generation's token, it opens the rows (`srvFilesLent`), reads the WAL row and puts it back at the same
phase with `unl` raised to `walOpenPos` at `s1` (`Open.spec`'s commit), or unchanged on abort. Its commit says a WAL
is there, with `P`, and gives the witness back. -/
theorem walRowUnl_auNcOpen {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (a : WalA GF) (iw : Nat) (P : WalDur → Prop) (o : Ph) (s1 : w64)
    (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask) (hrow : walRowUnl RowsT a iw P o) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    srvFilesLent Nk Wt RowsT RowsP ⊢ Wt o -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      AU <{ ∃∃ x : Option WalDur, WalFs.walDirIsI a.dir iw x }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDirIsI a.dir iw (x.map (fun d =>
            { d with unl := max d.unl (walOpenPos (d.H.map WalOpG.toM) s1) })),
          COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ (⌜∃ d : WalDur, x = some d ∧ P d⌝ ∗ Wt o) }>) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowUnl at hrow
  iintro #Hlent Hw Hnc
  iunfold srvFilesLent at Hlent
  iauintro
  unfold atomic_acc
  imod Hlent $$ %WalFs.walAuMask %o %hNk Hw Hnc with ⟨Hnc, HT, HP, Hcl⟩
  ihave ⟨%d, Hd, %hd, Hback⟩ := hrow $$ HT
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists (some d)
  iunfold WalFs.walDiskAtI at Hd
  iframe Hd
  isplit
  · iintro Hd
    imod Hclose with -
    ihave HT := Hback $$ %d.unl [Hd]
    · iunfold WalFs.walDiskAtI; iexact Hd
    imod Hcl $$ %o %(Std.IsPreorder.le_refl o) HT HP with Hw
    imodintro
    iframe Hnc Hw
  · iintro Hd
    imod Hclose with -
    isimp only [Option.map_some] at Hd
    ihave HT := Hback $$ %(max d.unl (walOpenPos (d.H.map WalOpG.toM) s1)) [Hd]
    · iunfold WalFs.walDiskAtI; iexact Hd
    imod Hcl $$ %o %(Std.IsPreorder.le_refl o) HT HP with Hw
    imodintro
    iframe Hnc Hw
    ipureintro; exact ⟨d, rfl, hd⟩

/-- **The crash-aware update the lent rows give `w.ReadAll()`**: as `walRowUnl_auNcOpen`, over the state itself, with
`ReadAll.spec`'s premise: monotone commits from `P` (`hP`), the newest snapshot pair `s` (for every state with `P`) or
a torn incarnation from the caller (persistent). -/
theorem walRowUnl_auNcRead {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (a : WalA GF) (iw : Nat) (P : WalDur → Prop) (o : Ph) (s : w64 × w64)
    (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask) (hrow : walRowUnl RowsT a iw P o)
    (hP : ∀ d, P d → walCommitMono (d.H.map WalOpG.toM)) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    srvFilesLent Nk Wt RowsT RowsP ⊢
      □ (⌜∀ d, P d → some s = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨ WalFs.walTornI a.dir iw) -∗
      Wt o -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI a.dir iw d ∗ ⌜walCommitMono (d.H.map WalOpG.toM)⌝ ∗
          (⌜some s = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨ WalFs.walTornI a.dir iw) }>
        @ WalFs.walAuMask, ∅
        <{ WalFs.walDiskAtI a.dir iw { d with unl := max d.unl (walOpenPos (d.H.map WalOpG.toM) s.1) },
          COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ (⌜P d⌝ ∗ Wt o) }>) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowUnl at hrow
  iintro #Hlent #Hs Hw Hnc
  iunfold srvFilesLent at Hlent
  iauintro
  unfold atomic_acc
  imod Hlent $$ %WalFs.walAuMask %o %hNk Hw Hnc with ⟨Hnc, HT, HP, Hcl⟩
  ihave ⟨%d, Hd, %hd, Hback⟩ := hrow $$ HT
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists d
  isplitl [Hd]
  · iframe Hd
    isplitr
    · ipureintro; exact hP d hd
    icases Hs with (%hs | #Ht)
    · ileft; ipureintro; exact hs d hd
    · iright; iexact Ht
  isplit
  · iintro ⟨Hd, -⟩
    imod Hclose with -
    ihave HT := Hback $$ %d.unl Hd
    imod Hcl $$ %o %(Std.IsPreorder.le_refl o) HT HP with Hw
    imodintro
    iframe Hnc Hw
  · iintro Hd
    imod Hclose with -
    ihave HT := Hback $$ %(max d.unl (walOpenPos (d.H.map WalOpG.toM) s.1)) Hd
    imod Hcl $$ %o %(Std.IsPreorder.le_refl o) HT HP with Hw
    imodintro
    iframe Hnc Hw
    ipureintro; exact hd

/-- **The crash-aware update the lent rows give `wal.Repair`**: as `walRowUnl_auNcOpen`, committing the state
unchanged (`Repair.spec`'s commit). -/
theorem walRowUnl_auNcRepair {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace)
    (Wt RowsT RowsP : Ph → IProp GF) (a : WalA GF) (iw : Nat) (P : WalDur → Prop) (o : Ph)
    (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask) (hrow : walRowUnl RowsT a iw P o) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    srvFilesLent Nk Wt RowsT RowsP ⊢ Wt o -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      AU <{ ∃∃ x : Option WalDur, WalFs.walDirIsI a.dir iw x }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDirIsI a.dir iw x,
          COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ (⌜∃ d : WalDur, x = some d ∧ P d⌝ ∗ Wt o) }>) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowUnl at hrow
  iintro #Hlent Hw Hnc
  iunfold srvFilesLent at Hlent
  iauintro
  unfold atomic_acc
  imod Hlent $$ %WalFs.walAuMask %o %hNk Hw Hnc with ⟨Hnc, HT, HP, Hcl⟩
  ihave ⟨%d, Hd, %hd, Hback⟩ := hrow $$ HT
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists (some d)
  iunfold WalFs.walDiskAtI at Hd
  iframe Hd
  isplit
  · iintro Hd
    imod Hclose with -
    ihave HT := Hback $$ %d.unl [Hd]
    · iunfold WalFs.walDiskAtI; iexact Hd
    imod Hcl $$ %o %(Std.IsPreorder.le_refl o) HT HP with Hw
    imodintro
    iframe Hnc Hw
  · iintro Hd
    imod Hclose with -
    ihave HT := Hback $$ %d.unl [Hd]
    · iunfold WalFs.walDiskAtI; iexact Hd
    imod Hcl $$ %o %(Std.IsPreorder.le_refl o) HT HP with Hw
    imodintro
    iframe Hnc Hw
    ipureintro; exact ⟨d, rfl, hd⟩

/-- **`wal.Open(lg, a.dir, sp)` on the lent rows** (the lent form of `wal.Open.spec`, beside it): the plain
precondition with the witness at a phase `o` whose rows hold the WAL (`walRowUnl`) and `srvFilesLent` in place of
the update. The update commits on both arms, so the witness comes back at `o`, with the state read (a WAL, with
`P`); the rest is the plain post. -/
theorem wal.Open.wp_filesLent
    (hOp : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.Open.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (lg : Loc) (a : WalA GF) (iw : Nat) (P : WalDur → Prop) (nm : GoString) (sp : Loc) (s : w64 × w64) (qp : Qp)
    (o : Ph) (hia : InArea a.r a.dir nm) (hnm : NameOk nm) (hca : cleanAbsPath a.r)
    (hpf : PathFits a.dir) (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask) (hrow : walRowUnl RowsT a iw P o) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
        WalFs.walAreaRes a.jr ∗ Fs.osCallPerm (Fs.callKey a.R a.r) 1 ∗ walSnapIdTerm sp s ∗ WalFs.walUnlockedTok ∗
        Wt o ∗ srvFilesLent Nk Wt RowsT RowsP }}
      (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Open)) (Val #lg)) (Val #a.dir)) (Val #sp))
    {{ (w : Loc) (err : GoInterface), RET (PairV #w #err);
        Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr ∗ Wt o ∗
        ∃ x : Option WalDur, ⌜∃ d : WalDur, x = some d ∧ P d⌝ ∗
        ((⌜err ≠ GoInterface.nil⌝ ∗ errReadable err ∗ WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.r) 1) ∨
         (⌜err = GoInterface.nil⌝ ∗ ⌜x ≠ none⌝ ∗ WalFs.walOpeningF w a.dir s iw ∗
           Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half)) }}) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hzap, #Hao, Hpath, Hres, Hcp, #Hsp, Htok, Hw, #Hlent⟩ HΦ
  ihave Hau := walRowUnl_auNcOpen Nk Wt RowsT RowsP a iw P o s.1 hNk hrow $$ Hlent Hw
  wp_apply (hOp lg a.R a.jr a.r a.dir nm sp s qp
      (fun x => iprop(⌜∃ d : WalDur, x = some d ∧ P d⌝ ∗ Wt o)) iw hia hnm hca hpf)
    $$ [Hpath Hres Hcp Htok Hau] as %w %err ⟨Hpath, Hres, %x, ⟨%hx, Hw⟩, Hr⟩
  · iframe; iframe #
  iapply HΦ
  iframe Hpath Hres Hw
  iexists x
  iframe Hr
  ipureintro; exact hx

/-- **`w.ReadAll()` on the lent rows** (the lent form of `WAL.ReadAll.spec`, beside it): the plain precondition with
the witness at a phase `o` whose rows hold the WAL (`walRowUnl`), `srvFilesLent`, and the update's premise (monotone
commits from `P`, `hP`; the newest snapshot pair `s` or a torn incarnation, persistent) in place of the update. The
update commits on both arms, so the witness comes back at `o`, with the state read (with `P`); the rest is the plain
post. -/
theorem wal.WAL.ReadAll.wp_filesLent
    (hRA : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.ReadAll.spec (GF := GF) walSrvP walSrvMr)
    [go.BasicIntoValInj] {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (a : WalA GF) (iw : Nat) (P : WalDur → Prop) (nm : GoString) (w : Loc) (s : w64 × w64) (qp qc : Qp) (o : Ph)
    (hia : InArea a.r a.dir nm) (hca : cleanAbsPath a.r) (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask)
    (hrow : walRowUnl RowsT a iw P o) (hP : ∀ d, P d → walCommitMono (d.H.map WalOpG.toM)) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
        WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
        Fs.osCallPerm (Fs.callKey a.R a.r) qc ∗ WalFs.walOpeningF w a.dir s iw ∗
        □ (⌜∀ d, P d → some s = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨ WalFs.walTornI a.dir iw) ∗
        Wt o ∗ srvFilesLent Nk Wt RowsT RowsP }}
      (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"ReadAll"))
        (Val #()))
    {{ (mdp : GoSlice) (hp : Loc) (sl : GoSlice) (err : GoInterface),
        RET (PairV (PairV (PairV #mdp #hp) #sl) #err);
        Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ Fs.osCallPerm (Fs.callKey a.R a.r) qc ∗ Wt o ∗
        ∃ d : WalDur, ⌜P d⌝ ∗
        ((⌜err ≠ GoInterface.nil⌝ ∗ WalFs.walReadFailedF walSrvMr w a.dir ∗ errIsTerm err ∗
          errReadable err) ∨
         (⌜err = GoInterface.nil⌝ ∗ ∃ (σ : StorContents) (esL : List Loc),
          ⌜walReadAllOk (d.H.map WalOpG.toM) d.cut s σ⌝ ∗ walSrvP.hsIn hp σ.hs ∗ sl ↦*□ esL ∗
          walEntsIn walSrvP esL σ.ents ∗ mdp ↦*□ d.metadata ∗
          WalFs.walOpenWFD walSrvP walSrvMr w a.dir iw (walPendDrop (d.H.map WalOpG.toM)) ∗
          WalFs.walNamed a.dir iw ∗ WalFs.walSyncedLb a.dir iw d.H.length ∗ WalFs.walLenLb w a.dir iw d.H.length ∗
          WalFs.walPurgeW w a.dir)) }}) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hao, Hpath, Hcp, Hop, #Hs, Hw, #Hlent⟩ HΦ
  ihave Hau := walRowUnl_auNcRead Nk Wt RowsT RowsP a iw P o s hNk hrow hP $$ Hlent Hs Hw
  ihave #Htt : (⌜True⌝ ∨ WalFs.walTornI a.dir iw : IProp GF) $$ []
  · ileft; ipureintro; trivial
  ihave Hhd : (if false = true then WalFs.walDecStopI a.dir iw else (True : IProp GF)) $$ []
  · isimp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
  wp_apply (hRA false a.R a.jr a.r a.dir nm w s qp qc (fun d => iprop(⌜P d⌝ ∗ Wt o)) iw True hia hca)
    $$ [Hpath Hcp Hop Hau Hhd] as %mdp %hp %sl %err ⟨Hpath, Hcp, %d, ⟨%hd, Hw⟩, Hr⟩
  · iframe; iframe #
  try isimp only [Bool.false_eq_true, ↓reduceIte] at Hr
  iapply HΦ
  iframe Hpath Hcp Hw
  iexists d
  isplitr
  · ipureintro; exact hd
  isimp only [walSrvP, ne_eq] at Hr
  isimp only [walSrvP, ne_eq]
  icases Hr with (Hr | ⟨%he, %-, Hr⟩)
  · ileft; iexact Hr
  · iright
    isplitr
    · ipureintro; exact he
    iexact Hr

/-- **`w.ReadAll()` on the lent rows, with R1's alternative `Pt`** (`wp_filesLent` with `WAL.ReadAll.spec`'s `Pt`:
the client's `Pt` or the incarnation torn, persistent; success gives `Pt`; ledger 2026-12-09, hNS H7 vse-wo): the plain precondition with
the witness at a phase `o` whose rows hold the WAL (`walRowUnl`), `srvFilesLent`, and the update's premise (monotone
commits from `P`, `hP`; the newest snapshot pair `s` or a torn incarnation, persistent) in place of the update. The
update commits on both arms, so the witness comes back at `o`, with the state read (with `P`); the rest is the plain
post. -/
theorem wal.WAL.ReadAll.wp_filesLentT
    (hRA : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.ReadAll.spec (GF := GF) walSrvP walSrvMr)
    [go.BasicIntoValInj] {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (a : WalA GF) (iw : Nat) (P : WalDur → Prop) (nm : GoString) (w : Loc) (s : w64 × w64) (qp qc : Qp) (o : Ph) (Pt : Prop)
    (hia : InArea a.r a.dir nm) (hca : cleanAbsPath a.r) (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask)
    (hrow : walRowUnl RowsT a iw P o) (hP : ∀ d, P d → walCommitMono (d.H.map WalOpG.toM)) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
        WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
        Fs.osCallPerm (Fs.callKey a.R a.r) qc ∗ WalFs.walOpeningF w a.dir s iw ∗
        □ (⌜∀ d, P d → some s = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨ WalFs.walTornI a.dir iw) ∗
        □ (⌜Pt⌝ ∨ WalFs.walTornI a.dir iw) ∗ Wt o ∗ srvFilesLent Nk Wt RowsT RowsP }}
      (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"ReadAll"))
        (Val #()))
    {{ (mdp : GoSlice) (hp : Loc) (sl : GoSlice) (err : GoInterface),
        RET (PairV (PairV (PairV #mdp #hp) #sl) #err);
        Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ Fs.osCallPerm (Fs.callKey a.R a.r) qc ∗ Wt o ∗
        ∃ d : WalDur, ⌜P d⌝ ∗
        ((⌜err ≠ GoInterface.nil⌝ ∗ WalFs.walReadFailedF walSrvMr w a.dir ∗ errIsTerm err ∗
          errReadable err) ∨
         (⌜err = GoInterface.nil⌝ ∗ ⌜Pt⌝ ∗ ∃ (σ : StorContents) (esL : List Loc),
          ⌜walReadAllOk (d.H.map WalOpG.toM) d.cut s σ⌝ ∗ walSrvP.hsIn hp σ.hs ∗ sl ↦*□ esL ∗
          walEntsIn walSrvP esL σ.ents ∗ mdp ↦*□ d.metadata ∗
          WalFs.walOpenWFD walSrvP walSrvMr w a.dir iw (walPendDrop (d.H.map WalOpG.toM)) ∗
          WalFs.walNamed a.dir iw ∗ WalFs.walSyncedLb a.dir iw d.H.length ∗ WalFs.walLenLb w a.dir iw d.H.length ∗
          WalFs.walPurgeW w a.dir)) }}) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hao, Hpath, Hcp, Hop, #Hs, #Htor, Hw, #Hlent⟩ HΦ
  ihave Hau := walRowUnl_auNcRead Nk Wt RowsT RowsP a iw P o s hNk hrow hP $$ Hlent Hs Hw
  ihave Hhd : (if false = true then WalFs.walDecStopI a.dir iw else (True : IProp GF)) $$ []
  · isimp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
  wp_apply (hRA false a.R a.jr a.r a.dir nm w s qp qc (fun d => iprop(⌜P d⌝ ∗ Wt o)) iw Pt hia hca)
    $$ [Hpath Hcp Hop Hau Hhd] as %mdp %hp %sl %err ⟨Hpath, Hcp, %d, ⟨%hd, Hw⟩, Hr⟩
  · iframe; iframe #
  try isimp only [Bool.false_eq_true, ↓reduceIte] at Hr
  iapply HΦ
  iframe Hpath Hcp Hw
  iexists d
  isplitr
  · ipureintro; exact hd
  isimp only [walSrvP, ne_eq] at Hr
  isimp only [walSrvP, ne_eq]
  iexact Hr

/-- **`wal.Repair(lg, a.dir)` on the lent rows** (the lent form of `wal.Repair.spec`, beside it; `openWALFromSnapshot`'s
torn arm): the plain precondition with the witness at a phase `o` whose rows hold the WAL (`walRowUnl`) and
`srvFilesLent` in place of the update. The update commits the state unchanged, so the witness comes back at `o`, with
the state read (a WAL, with `P`); the rest is the plain post. -/
theorem wal.Repair.wp_filesLent
    (hRp : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Repair.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (lg : Loc) (a : WalA GF) (iw : Nat) (P : WalDur → Prop) (nm : GoString) (qp : Qp) (o : Ph)
    (hia : InArea a.r a.dir nm) (hnm : NameOk nm) (hca : cleanAbsPath a.r)
    (hpf : PathFits a.dir) (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask) (hrow : walRowUnl RowsT a iw P o) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
        WalFs.walAreaRes a.jr ∗ Fs.osCallPerm (Fs.callKey a.R a.r) 1 ∗ WalFs.walUnlockedTok ∗
        Wt o ∗ srvFilesLent Nk Wt RowsT RowsP }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Repair)) (Val #lg)) (Val #a.dir))
    {{ (b : Bool), RET #b; Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr ∗
        Fs.osCallPerm (Fs.callKey a.R a.r) 1 ∗ (WalFs.walUnlockedTok ∨ ⌜b = false⌝) ∗ Wt o ∗
        ⌜∃ d : WalDur, P d⌝ }}) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hzap, #Hao, Hpath, Hres, Hcp, Htok, Hw, #Hlent⟩ HΦ
  ihave Hau := walRowUnl_auNcRepair Nk Wt RowsT RowsP a iw P o hNk hrow $$ Hlent Hw
  ihave Htt : (if false = true then WalFs.walDecStopI a.dir iw else (True : IProp GF)) $$ []
  · isimp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
  wp_apply (hRp false lg a.R a.jr a.r a.dir nm qp
      (fun x => iprop(⌜∃ d : WalDur, x = some d ∧ P d⌝ ∗ Wt o)) iw hia hnm hca hpf)
    $$ [Hpath Hres Hcp Htok Hau Htt] as %b ⟨Hpath, Hres, Hcp, Htok, ⟨%x, ⟨%hx, Hw⟩⟩, -⟩
  · iframe; iframe #
  iapply HΦ
  iframe Hpath Hres Hcp Htok Hw
  ipureintro
  obtain ⟨d, -, hd⟩ := hx
  exact ⟨d, hd⟩

end spec

end EtcdGrove
end Perennial
