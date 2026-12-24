/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/batchTx__commit.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__commit
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__begin
public import Perennial.Spec.time.Duration__Seconds
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Fatal
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBbolt
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RegLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.CommitK
public import Spec.go_etcd_io.bbolt.Tx__Commit
public import Spec.go_etcd_io.bbolt.Tx__Stats
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.GuardedSpecs
public import Proof.go_uber_org.zap.zapcore.ErrEncodable

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [go_etcd_io.bbolt.Assumptions] [go_uber_org.zap.Assumptions] [_root_.Perennial.time.Assumptions]

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt Fs in
/-- `Tx.Commit.spec` at `R :=` the update, with the identity wand (ledger 2026-12-06, the resource-to-update form):
the update in the pre, and back on the uncommitted error arm. -/
private theorem bbolt.Tx.Commit.spec_upd (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Commit_storage.spec (GF := GF) (hG := hG)) :
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (nc : Bool) (tx : Loc) (γ : bbolt.BoltName) (T : bbolt.TxView)
    (Q : Nat → IProp GF),
  {{ bbolt.boltTx (GF := GF) tx γ 1 T ∗ ⌜T.rw = true⌝ ∗
      bbolt.ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (D' : bbolt.Data) (ν : Nat), bbolt.boltStateV γ 1 D' ν }> @ ⊤ \ ↑γ.ns, ∅
        <{ ⌜D' = T.base⌝ ∗ bbolt.boltSynced γ ν ∗ bbolt.boltStateV γ 1 T.cur (ν + 1), COMM Q' (ν + 1) }>)) Q }}
    (App (Val (tx @!! go.GoType.PointerType go_etcd_io.bbolt.Tx.ty @!! go!"Commit")) (Val #()))
  {{ (err : GoInterface), RET #err; bbolt.txDone tx ∗ (∃ q, bbolt.txWr tx γ q ∗ bbolt.boltWr γ q false) ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ ν, Q ν ∗ bbolt.boltSynced γ ν) ∨
       (⌜err ≠ GoInterface.nil⌝ ∗ storageErr err ∗
         ((∃ ν, Q ν) ∨ bbolt.ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (D' : bbolt.Data) (ν : Nat), bbolt.boltStateV γ 1 D' ν }> @ ⊤ \ ↑γ.ns, ∅
                <{ ⌜D' = T.base⌝ ∗ bbolt.boltSynced γ ν ∗ bbolt.boltStateV γ 1 T.cur (ν + 1), COMM Q' (ν + 1) }>)) Q))) }} := by
  intro _ _ _ nc tx γ T Q
  iintro %Φ ⟨Hb, %hrw, Hu⟩ HΦ
  iapply (h nc tx γ T Q (bbolt.ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (D' : bbolt.Data) (ν : Nat), bbolt.boltStateV γ 1 D' ν }> @ ⊤ \ ↑γ.ns, ∅
        <{ ⌜D' = T.base⌝ ∗ bbolt.boltSynced γ ν ∗ bbolt.boltStateV γ 1 T.cur (ν + 1), COMM Q' (ν + 1) }>)) Q)) $$ [Hb Hu]
  · iframe Hb Hu
    isplitr
    · ipureintro; exact hrw
    iintro H; iexact H
  inext
  iintro %err ⟨Hd, -, ⟨%q, %m, Hw, Hb, -⟩, Hr⟩
  iapply HΦ
  iframe Hd Hr
  iexists q; iframe Hw
  iapply bbolt.boltWrM_boltWr; iexact Hb

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- (S3e) bbolt's canonical spec in the backend's vocabulary, at `theFs` (until then the
`_kv` spec `Tx.Commit_kv`). (backend-snapshot B1/B2, 2026-11-20) The commit point: bbolt's update is
fired through the backend's commit invariant (`cmtInv`), which holds the committed data's other
half and the snapshots' registrations; the batch lock's quarter of the open flag rules out its stopped
case. An ordinary commit arms every registration there with the batch lock's inputs at the new
committed data `S` (`obsIn`, given back; `regs_arm`), the commit counter up by one (`cntLb`). A
stopping commit (paid with the rest of the open flag, `stopPay`) stops the backend there and takes the
invariant's half out (`dbHalf`, for `Close`), leaving `bStopped` in its place. (#92 landing 1) At the batch
lock's generation, whose names `nm` the write transaction is at. -/
private theorem bbolt.kvGlue_Tx__Commit_kv (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Commit_storage.spec (GF := GF) (hG := hG)) :
  ∀ (db tx : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (path : GoString) (stop : Bool) (nm : DBNames)
    (D S : backend.Data) (n : Nat) (F : IProp GF),
  armStep γ P W Pk γ.db.ns F S n →
  γ.db.ns = dbNs path →
  ∀ (o' : Option (GMap (GoString × GoString) GoString)) (X' : GMap (GoString × GoString) GoString),
  (∀ X, o' = some X → X = X') → mkStep P D S X' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ ownDBN db γ.db nm D ∗ backend.txDB tx nm db ∗
      ownWTx tx nm D S ∗ cmtInv γ P W Pk ∗ fkRd γ P (S, ⟨∅, W64 0⟩) ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      (if stop then stopPay γ else iprop(F ∗ cntLb γ n)) ∗ ghostVar γ.dpd (1 : Qp).half o' }}
    (App (Val (tx @!! go.GoType.PointerType go_etcd_io.bbolt.Tx.ty @!! go!"Commit")) (Val #()))
  {{ (err : GoInterface), RET #err; backend.txDone tx ∗
      ((⌜err = GoInterface.nil⌝ ∗ ownDBN db γ.db nm S ∗ wrTok nm ∗ ghostVar γ.dpd (1 : Qp).half (some X') ∗
        (if stop then iprop(bStopped γ ∗ dbHalf γ.db S)
         else iprop(dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗
           cntLb γ (n + 1)))) ∨
        ⌜err ≠ GoInterface.nil⌝ ∗ zapcore.errEncodable err) }} := by
  intro db tx γ P W Pk path stop nm D S n F hA hns o' X' hb hs
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.isDB, backend.txLive, backend.txBytes, backend.ownWTx, backend.ownWTxG,
      backend.wBkt, backend.ownCur, backend.txDone, backend.txDB, onFs_none hfs]
    iintro %Φ ⟨-, -, H, -⟩ HΦ
    iexfalso; iexact H
  · simp only [backend.isDB, backend.txLive, backend.txBytes, backend.ownWTx,
      backend.ownWTxG, backend.wTxWr, backend.wrTok, backend.wBkt, backend.ownCur, backend.txDone, backend.txDB, backend.curAt_eq,
      backend.bktEnts_eq, backend.seekIdx_eq, onFs_some hfs]
    iintro %Φ ⟨-, Hown, #Hd, ⟨%G, Hl, #Hw1⟩, #Hinv, #Hfk, Hopn, Hsp, Hdp⟩ HΦ
    icases ownDBN_open db γ.db nm D $$ Hown with ⟨%gd, %hgd, Hgc, Hs, Hback⟩
    obtain ⟨hgn, -, hns'⟩ := hgd
    subst hgn
    have hE : (↑cmtN : CoPset) ⊆ ⊤ \ ↑gd.names.ns := by rw [hns', hns]; exact cmtN_dbNs path
    rw [← hns'] at hA
    cases stop
    · -- an ordinary commit: the invariant's half moves to `S`, every registration armed there
      simp only [Bool.false_eq_true, ↓reduceIte]
      ihave Hau : AU <{ ∃∃ (D' : backend.Data), bbolt.boltState gd.names 1 D' }> @ ⊤ \ ↑gd.names.ns, ∅
          <{ ⌜D' = D⌝ ∗ bbolt.boltState gd.names 1 S,
             COMM genCur γ.db (1 : Qp).half.half (some gd) ∗ bbolt.boltState gd.names (1 : Qp).half S ∗
               dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗
               cntLb γ (n + 1) ∗ ghostVar γ.dpd (1 : Qp).half (some X') }> $$ [Hgc Hs Hopn Hsp Hdp]
      · iauintro
        unfold atomic_acc
        iunfold cmtInv at Hinv
        iinv Hinv with Hb Hclose <;> try exact hE
        iunfold cmtBody at Hb
        icases Hb with (⟨%Dc, %dbm, >Hh, #Hfk0, Hregs, >Hdm⟩ | ⟨>#Hst, -⟩)
        rotate_left
        · unfold bStopped
          icombine Hopn Hst gives %Hcb
          exact absurd Hcb.2 (by decide)
        -- (#92 landing 2a) not swapping: the batch lock's share of the current generation is at `some gd`
        icases Hh with (Hh | ⟨Hsw, -⟩)
        rotate_left
        · ihave %Hag := genCur_agree γ.db _ _ _ _ $$ [$Hgc $Hsw]
          exact absurd Hag (Option.some_ne_none gd)
        icases dbHalfAt_agree γ.db gd _ dbm Dc $$ [$Hgc $Hh] with ⟨Hgc, -, Hh, Hhb⟩
        ihave %HD := bbolt.boltState_agree gd.names _ _ D Dc $$ [Hs Hh]
        · iframe Hs Hh
        subst HD
        ihave Hw := (backend.boltState_halves gd.names D).2 $$ [Hs Hh]
        · iframe Hs Hh
        iapply fupd_mask_intro Std.LawfulSet.empty_subset
        iintro Hcl
        isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
        iexists D
        iframe Hw
        isplit
        · iintro Hw
          imod Hcl with -
          icases (backend.boltState_halves gd.names D).1 $$ Hw with ⟨Hs, Hh⟩
          imod Hclose $$ [Hh Hhb Hregs Hdm] with -
          · inext
            iunfold cmtBody
            ileft
            iexists D, gd
            isplitl [Hh Hhb]
            · ileft; iapply Hhb $$ Hh
            iframe Hregs Hdm
            iframe #
          imodintro
          iframe Hgc Hs Hopn Hsp Hdp
        · iintro ⟨-, Hw⟩
          imod Hcl with -
          icases Hsp with ⟨Hi, #Hlb⟩
          imod (hA D) $$ [$Hi $Hregs $Hlb] with ⟨Hi, Hregs, #Hlb'⟩
          icases (backend.boltState_halves gd.names S).1 $$ Hw with ⟨Hs, Hh⟩
          imod dmarkOk_commit γ P D S X' o' hs hb $$ Hdm Hdp with ⟨Hdm, Hdp⟩
          imod Hclose $$ [Hh Hhb Hregs Hdm] with -
          · inext
            iunfold cmtBody
            ileft
            iexists S, gd
            isplitl [Hh Hhb]
            · ileft; iapply Hhb $$ Hh
            iframe Hregs Hdm
            iframe #
          imodintro
          iframe Hgc Hs Hopn Hi Hlb' Hdp
      have h' := bbolt.Tx.Commit.spec_upd h false tx gd.names (wView D S G)
        (fun _ => iprop(genCur γ.db (1 : Qp).half.half (some gd) ∗ bbolt.boltState gd.names (1 : Qp).half S ∗
          dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ (n + 1) ∗
          ghostVar γ.dpd (1 : Qp).half (some X')))
      try simp only [bbolt.ncAUd, wView.proj_rw, wView.proj_base, wView.proj_cur, wView.proj_gen, TxView.ro.proj_rw, TxView.ro.proj_base, TxView.ro.proj_cur, TxView.ro.proj_gen, wView_setBkt, wView_dropBkt] at h'
      ihave Hau := bbolt.commitAU_of_unversioned gd.names D S _ $$ Hau
      wp_apply h' $$ [$Hl $Hau] as %err ⟨#Hdn, Hwq, Hr⟩
      all_goals try (ipureintro; first | trivial | rfl)
      iapply HΦ; iframe Hdn
      icases Hr with (⟨%He, %νc, ⟨Hgc, Hs, Hopn, Hi, #Hlb', Hdp⟩, -⟩ | ⟨%He, #Hee, -⟩)
      · ileft; isplitr; · ipureintro; exact He
        iframe Hopn Hi Hlb' Hdp
        isplitl [Hback Hgc Hs]
        · iapply Hback $$ Hgc Hs
        iapply (backend.boltWr_back tx gd.names) $$ Hw1 Hwq
      · iright; isplitr; (ipureintro; exact He)
        first | iexact Hee | iapply zapcore.errEncodable_of_storage $$ Hee
    · -- the stop's commit: the backend stopped there, the invariant's half taken out
      simp only [↓reduceIte]
      ihave Hau : AU <{ ∃∃ (D' : backend.Data), bbolt.boltState gd.names 1 D' }> @ ⊤ \ ↑gd.names.ns, ∅
          <{ ⌜D' = D⌝ ∗ bbolt.boltState gd.names 1 S,
             COMM genCur γ.db (1 : Qp).half.half (some gd) ∗ bbolt.boltState gd.names 1 S ∗ bStopped γ ∗
               (∀ D' : backend.Data, bbolt.boltState gd.names (1 : Qp).half D' -∗ dbHalf γ.db D') ∗
               ghostVar γ.dpd (1 : Qp).half (some X') }> $$
          [Hgc Hs Hopn Hsp Hdp]
      · iauintro
        unfold atomic_acc
        iunfold cmtInv at Hinv
        iinv Hinv with Hb Hclose <;> try exact hE
        iunfold cmtBody at Hb
        icases Hb with (⟨%Dc, %dbm, >Hh, #Hfk0, Hregs, >Hdm⟩ | ⟨>#Hst, -⟩)
        rotate_left
        · unfold bStopped
          icombine Hopn Hst gives %Hcb
          exact absurd Hcb.2 (by decide)
        -- (#92 landing 2a) not swapping: the batch lock's share of the current generation is at `some gd`
        icases Hh with (Hh | ⟨Hsw, -⟩)
        rotate_left
        · ihave %Hag := genCur_agree γ.db _ _ _ _ $$ [$Hgc $Hsw]
          exact absurd Hag (Option.some_ne_none gd)
        icases dbHalfAt_agree γ.db gd _ dbm Dc $$ [$Hgc $Hh] with ⟨Hgc, -, Hh, Hhb⟩
        ihave %HD := bbolt.boltState_agree gd.names _ _ D Dc $$ [Hs Hh]
        · iframe Hs Hh
        subst HD
        ihave Hw := (backend.boltState_halves gd.names D).2 $$ [Hs Hh]
        · iframe Hs Hh
        iapply fupd_mask_intro Std.LawfulSet.empty_subset
        iintro Hcl
        isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
        iexists D
        iframe Hw
        isplit
        · iintro Hw
          imod Hcl with -
          icases (backend.boltState_halves gd.names D).1 $$ Hw with ⟨Hs, Hh⟩
          imod Hclose $$ [Hh Hhb Hregs Hdm] with -
          · inext
            iunfold cmtBody
            ileft
            iexists D, gd
            isplitl [Hh Hhb]
            · ileft; iapply Hhb $$ Hh
            iframe Hregs Hdm
            iframe #
          imodintro
          iframe Hgc Hs Hopn Hsp Hdp
        · iintro ⟨-, Hw⟩
          imod Hcl with -
          imod opn_stop_cmt γ $$ [$Hopn $Hsp] with #Hbs
          ihave Hds := dmarkOk_stop γ P D $$ Hdm
          imod dmarkStop_set γ o' (some X') $$ Hds Hdp with ⟨Hds, Hdp⟩
          imod Hclose $$ [Hds] with -
          · inext
            iunfold cmtBody
            iright
            iframe Hbs Hds
          imodintro
          iframe Hgc Hw Hbs Hdp
          iintro %D' HD'
          iapply dbHalfAt_dbHalf
          iapply Hhb $$ HD'
      have h' := bbolt.Tx.Commit.spec_upd h false tx gd.names (wView D S G)
        (fun _ => iprop(genCur γ.db (1 : Qp).half.half (some gd) ∗ bbolt.boltState gd.names 1 S ∗ bStopped γ ∗
          (∀ D' : backend.Data, bbolt.boltState gd.names (1 : Qp).half D' -∗ dbHalf γ.db D') ∗
          ghostVar γ.dpd (1 : Qp).half (some X')))
      try simp only [bbolt.ncAUd, wView.proj_rw, wView.proj_base, wView.proj_cur, wView.proj_gen, TxView.ro.proj_rw, TxView.ro.proj_base, TxView.ro.proj_cur, TxView.ro.proj_gen, wView_setBkt, wView_dropBkt] at h'
      ihave Hau := bbolt.commitAU_of_unversioned gd.names D S _ $$ Hau
      wp_apply h' $$ [$Hl $Hau] as %err ⟨#Hdn, Hwq, Hr⟩
      all_goals try (ipureintro; first | trivial | rfl)
      iapply HΦ; iframe Hdn
      icases Hr with (⟨%He, %νc, ⟨Hgc, Hw, #Hbs, Hhb, Hdp⟩, -⟩ | ⟨%He, #Hee, -⟩)
      · ileft; isplitr; · ipureintro; exact He
        icases (backend.boltState_halves gd.names S).1 $$ Hw with ⟨Hs, Hh⟩
        iframe Hbs Hdp
        isplitl [Hback Hgc Hs]
        · iapply Hback $$ Hgc Hs
        isplitl [Hw1 Hwq]
        · iapply (backend.boltWr_back tx gd.names) $$ Hw1 Hwq
        iapply Hhb $$ Hh
      · iright; isplitr; (ipureintro; exact He)
        first | iexact Hee | iapply zapcore.errEncodable_of_storage $$ Hee

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- (S3e) bbolt's canonical spec in the backend's vocabulary, at `theFs` (until then the
`_kv` spec `Tx.Stats_kv`). -/
private theorem bbolt.kvGlue_Tx__Stats_kv (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Stats.spec (GF := GF) (hG := hG)) :
  ∀ (tx : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ backend.txDone tx }}
    (App (Val (tx @!! go.GoType.PointerType go_etcd_io.bbolt.Tx.ty @!! go!"Stats")) (Val #()))
  {{ (s : TxStats), RET #s; True }} := by
  intro tx
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.ownDB, backend.isDB, backend.txLive, backend.txBytes, backend.ownWTx, backend.ownWTxG,
      backend.wBkt, backend.ownCur, backend.txDone, backend.txDB, onFs_none hfs]
    iintro %Φ ⟨-, H⟩ HΦ
    iexfalso; iexact H
  · simp only [backend.ownDB, backend.isDB, backend.txLive, backend.txBytes, backend.ownWTx, backend.ownWTxG,
      backend.wBkt, backend.ownCur, backend.txDone, backend.txDB, backend.curAt_eq, backend.bktEnts_eq, backend.seekIdx_eq,
      onFs_some hfs]
    iintro %Φ ⟨-, #Hd⟩ HΦ
    have h' := h tx
    try simp only [wView.proj_rw, wView.proj_base, wView.proj_cur, wView.proj_gen, TxView.ro.proj_rw, TxView.ro.proj_base, TxView.ro.proj_cur, TxView.ro.proj_gen, wView_setBkt, wView_dropBkt] at h'
    wp_apply h' $$ [$Hd] as %s -
    iapply HΦ; itrivial


open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- (backend-snapshot B2) **A no-op commit arms the registrations**: nothing pending, the writer's
contents are the committed data `C` (`sessWf`), so the batch lock's inputs at it arm every
registration there, the counter up by one (as at a commit point, without bbolt). -/
private theorem cmt_arm_noop (γ : BNames) (P : BParams) (W Pk : IProp GF) (db : Loc) (path : GoString) (nm : DBNames)
    (C : backend.Data) (n : Nat) (F : IProp GF) (hA : armStep γ P W Pk γ.db.ns F C n)
    (hns : γ.db.ns = dbNs path) :
    cmtInv γ P W Pk ∗ ownDBN db γ.db nm C ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      F ∗ cntLb γ n ⊢
    |={⊤}=> ownDBN db γ.db nm C ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      F ∗ cntLb γ (n + 1) := by
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · iintro ⟨-, Hown, -⟩
    iunfold ownDBN at Hown
    icases Hown with ⟨%gd, -, -, -, H⟩
    isimp only [onFs_none hfs] at H
    iexfalso; iexact H
  · iintro ⟨#Hinv, Hown, Hopn, Hi, #Hlb⟩
    icases ownDBN_open db γ.db nm C $$ Hown with ⟨%gd, %hgd, Hgc, Hs, Hback⟩
    obtain ⟨hgn, -, -⟩ := hgd
    subst hgn
    iunfold cmtInv at Hinv
    iinv Hinv with Hb Hclose
    iunfold cmtBody at Hb
    icases Hb with (⟨%Dc, %dbm, >Hh, #Hfk0, Hregs, >Hdm⟩ | ⟨>#Hst, -⟩)
    rotate_left
    · unfold bStopped
      icombine Hopn Hst gives %Hcb
      exact absurd Hcb.2 (by decide)
    icases Hh with (Hh | ⟨Hsw, -⟩)
    rotate_left
    · ihave %Hag := genCur_agree γ.db _ _ _ _ $$ [$Hgc $Hsw]
      exact absurd Hag (Option.some_ne_none gd)
    icases dbHalfAt_agree γ.db gd _ dbm Dc $$ [$Hgc $Hh] with ⟨Hgc, -, Hh, Hhb⟩
    ihave %HD := bbolt.boltState_agree gd.names _ _ C Dc $$ [Hs Hh]
    · iframe Hs Hh
    subst HD
    have hsub : cmtMask γ.db.ns ⊆ ⊤ \ ↑cmtN := by
      intro x hx
      rw [Iris.Std.LawfulSet.mem_diff] at hx ⊢
      exact ⟨CoPset.mem_full, hx.2⟩
    imod ((hA C).trans (fupd_mask_mono hsub)) $$ [$Hi $Hregs $Hlb] with ⟨Hi, Hregs, #Hlb'⟩
    imod Hclose $$ [Hh Hhb Hregs Hdm] with -
    · inext
      iunfold cmtBody
      ileft
      iexists C, gd
      isplitl [Hh Hhb]
      · ileft; iapply Hhb $$ Hh
      iframe Hregs Hdm
      iframe #
    imodintro
    iframe Hopn Hi Hlb'
    iapply Hback $$ Hgc Hs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- (G1, 2026-11-28) **`kvGlue_Tx__Commit_kv` in the backend's mode `md`**: the plain case is it; in crash mode
the commit point is `CommitK.lean`'s (`cmtK_commitAU`, `cmtK_stopAU`: bbolt's versioned update through the record),
and a stopping commit hands nothing out (the record stays in the invariant). -/
private theorem bbolt.kvGlue_Tx__Commit_kvM (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Commit_storage.spec (GF := GF) (hG := hG)) (md : BMode hlc GF) :
  ∀ (db tx : Loc) (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (path : GoString) (stop : Bool)
    (nm : DBNames) (D S : backend.Data) (n : Nat) (F : IProp GF),
  armStep γ P W Pk γ.db.ns F S n →
  γ.db.ns = dbNs path →
  ∀ (o' : Option (GMap (GoString × GoString) GoString)) (X' : GMap (GoString × GoString) GoString),
  (∀ X, o' = some X → X = X') → mkStep P D S X' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ ownDBN db γ.db nm D ∗ backend.txDB tx nm db ∗
      ownWTx tx nm D S ∗ cmtInvMH γ P W Pk Pkh Pr md Hk ∗ fkRd γ P (S, ⟨∅, W64 0⟩) ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      (if stop then iprop(stopPay γ ∗ F) else iprop(F ∗ cntLb γ n)) ∗ cmtCertR γ P W Pkh Pr F D S md Hk ∗ £ 1 ∗
      ghostVar γ.dpd (1 : Qp).half o' }}
    (App (Val (tx @!! go.GoType.PointerType go_etcd_io.bbolt.Tx.ty @!! go!"Commit")) (Val #()))
  {{ (err : GoInterface), RET #err; backend.txDone tx ∗
      ((⌜err = GoInterface.nil⌝ ∗
        (∃ o'' : Option (GMap (GoString × GoString) GoString), ⌜∀ X, o'' = some X → X = X'⌝ ∗
          ghostVar γ.dpd (1 : Qp).half o'') ∗
        ownDBN db γ.db nm S ∗ wrTok nm ∗
        (if stop then iprop(bStopped γ ∗ stopOutM γ md.tagOf S ∗ F)
         else iprop(dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗
           cntLb γ (n + 1)))) ∨
        ⌜err ≠ GoInterface.nil⌝ ∗ zapcore.errEncodable err) }} := by
  cases md with
  | plain =>
    simp only [cmtInvMH, stopOutM, BMode.tagOf, cmtCertR, Option.isNone_none, ↓reduceIte]
    intro db tx γ P W Pk Pkh Pr Hk path stop nm D S n F hA hns o' X' hb hs
    iintro %Φ ⟨Hpkg, Hown, Htxdb, Hwtx, ⟨Hinv, -⟩, Hfk, Hopn, Hsp, -, -, Hdp⟩ HΦ
    cases stop
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 := bbolt.kvGlue_Tx__Commit_kv h db tx γ P W Pk path false nm D S n F hA hns o' X' hb hs
      simp only [Bool.false_eq_true, ↓reduceIte] at h0
      iapply h0 $$
        [$Hpkg $Hown $Htxdb $Hwtx $Hinv $Hfk $Hopn $Hsp $Hdp]
      inext
      iintro %err ⟨Hdn, Hr⟩
      iapply HΦ
      iframe Hdn
      icases Hr with (⟨%He, Hown, Hwr, Hdp, Hx⟩ | ⟨%He, #Hee⟩)
      · ileft
        iframe Hown Hwr Hx
        isplitr
        · ipureintro; exact He
        iexists (some X')
        iframe Hdp
        ipureintro; intro X hX; cases hX; rfl
      · iright; isplitr; (ipureintro; exact He)
        first | iexact Hee | iapply zapcore.errEncodable_of_storage $$ Hee
    · simp only [↓reduceIte]
      icases Hsp with ⟨Hsp, HF⟩
      have h0 := bbolt.kvGlue_Tx__Commit_kv h db tx γ P W Pk path true nm D S n F hA hns o' X' hb hs
      simp only [↓reduceIte] at h0
      iapply h0 $$
        [$Hpkg $Hown $Htxdb $Hwtx $Hinv $Hfk $Hopn $Hsp $Hdp]
      inext
      iintro %err ⟨Hdn, Hr⟩
      iapply HΦ
      iframe Hdn
      try simp only [↓reduceIte]
      icases Hr with (⟨%He, Hown, Hwr, Hdp, Hbs, Hh⟩ | ⟨%He, #Hee⟩)
      · ileft
        iframe Hown Hwr Hbs Hh HF
        isplitr
        · ipureintro; exact He
        iexists (some X')
        iframe Hdp
        ipureintro; intro X hX; cases hX; rfl
      · iright; isplitr; (ipureintro; exact He)
        first | iexact Hee | iapply zapcore.errEncodable_of_storage $$ Hee
  | crash i0 KB IC Out gic gout γt gq hh hKBt =>
    simp only [cmtInvMH, stopOutM, BMode.tagOf, cmtCertR, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    subst hh
    intro db tx γ P W Pk Pkh Pr Hk path stop nm D S n F hA hns o' X' hb hs
    rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
    · simp only [backend.isDB, backend.txLive, backend.txBytes, backend.ownWTx, backend.ownWTxG,
        backend.wBkt, backend.ownCur, backend.txDone, backend.txDB, onFs_none hfs]
      iintro %Φ ⟨-, -, H, -⟩ HΦ
      iexfalso; iexact H
    · simp only [backend.isDB, backend.txLive, backend.txBytes, backend.ownWTx,
        backend.ownWTxG, backend.wTxWr, backend.wrTok, backend.wBkt, backend.ownCur, backend.txDone, backend.txDB, backend.curAt_eq,
        backend.bktEnts_eq, backend.seekIdx_eq, onFs_some hfs]
      iintro %Φ ⟨-, Hown, #Hd, ⟨%G, Hl, #Hw1⟩, #Hinv, #Hfk, Hopn, Hsp, Hcert, Hlc, Hdp⟩ HΦ
      icases ownDBN_open db γ.db nm D $$ Hown with ⟨%gd, %hgd, Hgc, Hs, Hback⟩
      obtain ⟨hgn, -, hns'⟩ := hgd
      subst hgn
      have hE : (↑cmtN : CoPset) ⊆ ⊤ \ ↑gd.names.ns := by rw [hns', hns]; exact cmtN_dbNs path
      cases stop
      · -- an ordinary commit: through the record
        simp only [Bool.false_eq_true, ↓reduceIte]
        icases Hsp with ⟨Hi, #Hlb⟩
        ihave Hau := cmtK_commitAU nex hfs γ P W Pk Pkh Pr Hk gd KB hKBt IC Out gic gout γt D S n F hA hE o' X' hb hs $$
          [$Hinv $Hgc $Hfk $Hs $Hopn $Hi $Hlb $Hcert $Hlc $Hdp]
        have h' := bbolt.Tx.Commit.spec_upd h true tx gd.names (wView D S G)
          (fun _ => iprop(genCur γ.db (1 : Qp).half.half (some gd) ∗ bbolt.boltState gd.names (1 : Qp).half S ∗
            dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ (n + 1) ∗
            ghostVar γ.dpd (1 : Qp).half (some X')))
        try simp only [bbolt.ncAUd, wView.proj_rw, wView.proj_base, wView.proj_cur, wView.proj_gen, TxView.ro.proj_rw, TxView.ro.proj_base, TxView.ro.proj_cur, TxView.ro.proj_gen, wView_setBkt, wView_dropBkt] at h'
        wp_apply h' $$ [$Hl $Hau] as %err ⟨#Hdn, Hwq, Hr⟩
        all_goals try (ipureintro; first | trivial | rfl)
        iapply HΦ; iframe Hdn
        icases Hr with (⟨%He, %νc, ⟨Hgc, Hs, Hopn, Hi, #Hlb', Hdp⟩, -⟩ | ⟨%He, #Hee, -⟩)
        · ileft; isplitr; · ipureintro; exact He
          isplitl [Hdp]
          · iexists (some X'); iframe Hdp; ipureintro; intro X hX; cases hX; rfl
          iframe Hopn Hi Hlb'
          isplitl [Hback Hgc Hs]
          · iapply Hback $$ Hgc Hs
          iapply (backend.boltWr_back tx gd.names) $$ Hw1 Hwq
        · iright; isplitr; (ipureintro; exact He)
          first | iexact Hee | iapply zapcore.errEncodable_of_storage $$ Hee
      · -- the stop's commit: the backend stopped there, the record kept in the invariant
        simp only [↓reduceIte]
        icases Hsp with ⟨Hsp, HF⟩
        ihave Hau := cmtK_stopAU nex hfs γ P W Pk Pkh Pr Hk gd KB hKBt IC Out gic gout γt D S F hE o' X' $$
          [$Hinv $Hgc $Hs $Hopn $Hsp $HF $Hcert $Hlc $Hdp]
        have h' := bbolt.Tx.Commit.spec_upd h true tx gd.names (wView D S G)
          (fun _ => iprop(genCur γ.db (1 : Qp).half.half (some gd) ∗ bbolt.boltState gd.names (1 : Qp).half S ∗
            bStopped γ ∗ recTok γ ∗ F ∗ ghostVar γ.dpd (1 : Qp).half (some X')))
        try simp only [bbolt.ncAUd, wView.proj_rw, wView.proj_base, wView.proj_cur, wView.proj_gen, TxView.ro.proj_rw, TxView.ro.proj_base, TxView.ro.proj_cur, TxView.ro.proj_gen, wView_setBkt, wView_dropBkt] at h'
        wp_apply h' $$ [$Hl $Hau] as %err ⟨#Hdn, Hwq, Hr⟩
        all_goals try (ipureintro; first | trivial | rfl)
        iapply HΦ; iframe Hdn
        icases Hr with (⟨%He, %νc, ⟨Hgc, Hs, #Hbs, Hct, HF, Hdp⟩, -⟩ | ⟨%He, #Hee, -⟩)
        · ileft; isplitr; · ipureintro; exact He
          isplitl [Hdp]
          · iexists (some X'); iframe Hdp; ipureintro; intro X hX; cases hX; rfl
          iframe Hbs Hct HF
          isplitl [Hback Hgc Hs]
          · iapply Hback $$ Hgc Hs
          iapply (backend.boltWr_back tx gd.names) $$ Hw1 Hwq
        · iright; isplitr; (ipureintro; exact He)
          first | iexact Hee | iapply zapcore.errEncodable_of_storage $$ Hee

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- (G1) **`cmt_arm_noop` in the backend's mode `md`**. -/
private theorem cmt_arm_noopM (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (db : Loc) (path : GoString) (nm : DBNames)
    (C : backend.Data) (n : Nat) (F : IProp GF) (hA : armStep γ P W Pk γ.db.ns F C n)
    (hns : γ.db.ns = dbNs path) (md : BMode hlc GF) {Hk : Data → IProp GF} :
    cmtInvMH γ P W Pk Pkh Pr md Hk ∗ ownDBN db γ.db nm C ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      F ∗ cntLb γ n ⊢
    |NC={⊤}=> ownDBN db γ.db nm C ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      F ∗ cntLb γ (n + 1) := by
  cases md with
  | plain =>
    refine (sep_mono_left (cmtInvMH_plain γ P W Pk Pkh Pr Hk)).trans ?_
    iintro ⟨⟨#Hc, -⟩, Ho, Hd, HF, Hl⟩
    iapply (cmt_arm_noop γ P W Pk db path nm C n F hA hns).trans ncfupd_of_fupd
    iframe Hc Ho Hd HF Hl
  | crash i0 KB IC Out gic gout γt gq hh hKBt =>
    simp only [cmtInvMH]
    subst hh
    rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
    · iintro ⟨-, Hown, -⟩
      iunfold ownDBN at Hown
      icases Hown with ⟨%gd, -, -, -, H⟩
      isimp only [onFs_none hfs] at H
      iexfalso; iexact H
    · iintro ⟨#Hinv, Hown, Hopn, Hi, #Hlb⟩ Hnc
      icases ownDBN_open db γ.db nm C $$ Hown with ⟨%gd, %hgd, Hgc, Hs, Hback⟩
      obtain ⟨hgn, -, -⟩ := hgd
      subst hgn
      imod cmtK_arm_noop nex hfs γ P W Pk Pkh Pr Hk gd KB IC Out gic gout γt C n F hA $$
        [$Hinv $Hgc $Hs $Hopn $Hi $Hlb] Hnc with ⟨Hnc, Hgc, Hs, Hopn, Hi, #Hlb'⟩
      imodintro
      iframe Hnc Hopn Hi Hlb'
      iapply Hback $$ Hgc Hs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- (d6 (3b), 2026-12-07) **The writer's base synced, in the backend's mode `md`**: plain, the tag `none`; crash,
the record and the payload resynced by the live writer (`cmtK_sync`), the client's output `Out D` with its saved name.
(#92 landing 1) The batch lock's database `db0` (at data `C0`) names the writer's generation. -/
private theorem cmt_syncM (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (tx db0 : Loc) (nm : DBNames) (C0 D S : backend.Data)
    (md : BMode hlc GF) {Hk : Data → IProp GF} :
    cmtInvMH γ P W Pk Pkh Pr md Hk ∗ bModeTag γ md.tagOf ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      ownDBN db0 γ.db nm C0 ∗ ownWTx tx nm D S ⊢
    |NC={⊤}=> dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ ownDBN db0 γ.db nm C0 ∗ ownWTx tx nm D S ∗
      bSynced γ D := by
  cases md with
  | plain =>
    simp only [cmtInvMH, BMode.tagOf]
    refine Entails.trans ?_ ncfupd_of_fupd
    iintro ⟨-, #Htag, Hopn, Hown, Hw⟩
    imodintro
    iframe Hopn Hown Hw
    unfold bSynced
    ileft; iexact Htag
  | crash i0 KB IC Out gic gout γt gq hh hKBt =>
    simp only [cmtInvMH, BMode.tagOf]
    subst hh
    rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
    · simp only [backend.ownWTx, backend.ownWTxG, backend.txLive, onFs_none hfs]
      iintro ⟨-, -, -, -, %G, H, -⟩
      iexfalso; iexact H
    · simp only [backend.ownWTx, backend.ownWTxG]
      iintro ⟨#Hinv, #Htag, Hopn, Hown, %G, Hl, #Hw⟩ Hnc
      icases ownDBN_open db0 γ.db nm C0 $$ Hown with ⟨%gd, %hgd, Hgc, Hs, Hback⟩
      obtain ⟨hgn, -, -⟩ := hgd
      subst hgn
      imod cmtK_sync nex hfs γ P W Pk Pkh Pr Hk gd KB hKBt IC Out gic gout γt tx D S G $$ [$Hinv $Hgc $Hopn $Hl] Hnc with
        ⟨Hnc, Hgc, Hopn, Hl, #Hout⟩
      imodintro
      iframe Hnc Hopn
      isplitl [Hback Hgc Hs]
      · iapply Hback $$ Hgc Hs
      isplitl [Hl]
      · iexists G; iframe Hl Hw
      unfold bSynced
      iright
      iexists gout, Out
      iframe Hout
      iunfold cmtInvKcH at Hinv
      icases Hinv with ⟨-, -, -, -, #Hg, #Hs, -⟩
      iframe Hg Hs

/-- `batchTx.commit.specG` without the keep-open mode (its stop is `CommitAndStop`'s). -/
private abbrev commitSpecG0 : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (b t db : Loc) (st : BSess)
    (stop : Bool) (n : Nat) (F : IProp GF) (md : BMode hlc GF),
  armStep γ P W Pk γ.db.ns F st.S n →
  mkStep P st.C st.S (dlR P st.dl) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendG G γ P W Pk b Pr ∗ cmtInvMH γ P W Pk Pkh Pr md Hk ∗ bModeTag γ md.tagOf ∗
      bF go!"batchTx" b ↦□ t ∗ btW γ t st ∗ ownDBN db γ.db st.nm st.C ∗ txDB st.tx st.nm db ∗
      sync.ownRWMutex (bF go!"mu" b) (bmGuard γ.db b) ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      (if stop then iprop(stopPay γ ∗ F) else iprop(F ∗ cntLb γ n)) ∗
      cmtCertR γ P W Pkh Pr F st.C st.S md Hk ∗ fkRd γ P (st.S, ⟨∅, W64 0⟩) ∗ dpdHalf γ P st ∗
      ⌜st.pend = W64 0 → st.S = st.C⌝ }}
    (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"commit")) (Val #stop))
  {{ RET #(); sync.ownRWMutex (bF go!"mu" b) (bmGuard γ.db b) ∗ dpdHalf γ P st ∗
      ((⌜st.pend = W64 0 ∧ stop = false⌝ ∗ btW γ t st ∗ ownDBN db γ.db st.nm st.C ∗ txDB st.tx st.nm db ∗
          dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ (n + 1) ∗ bSynced γ st.S) ∨
       (⌜¬ (st.pend = W64 0 ∧ stop = false)⌝ ∗ ownDBN db γ.db st.nm st.S ∗ pendOf t ↦ W64 0 ∗
        ∃ tx' : Loc, txFOf t ↦ tx' ∗
          (if stop then iprop(bStopped γ ∗ (∃ t, bModeTag γ t ∗ stopOutM γ t st.S) ∗ F)
           else iprop(ownWTx tx' st.nm st.S st.S ∗ txDB tx' st.nm db ∗
             dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ (n + 1) ∗ bSynced γ st.S)))) }}

private theorem commit_wp_proofG0
    (hCommit : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Commit_storage.spec (GF := GF) (hG := hG))
    (hStats : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Stats.spec (GF := GF) (hG := hG))
    (hSeconds : time.Duration.Seconds.spec (GF := GF) (hG := hG))
    (hError : zap.Error.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (hBegin : backend.backend.begin.spec (GF := GF) (hG := hG)) :
    commitSpecG0 (GF := GF) (hG := hG) := by
  replace hStats := bbolt.kvGlue_Tx__Stats_kv hStats
  intro G γ P W Pk Pkh Pr Hk b t db st stop n F md hArm hMk
  wp_start as ⟨#Hb, #Hcmt, #Htag, #Ht, Hw, Hown, #Htxdb, Hmu, Hopn, Hsp, Hcert, #HfkS, Hdpd, %hSC⟩
  icases dpdHalf_open γ P st md $$ [$Htag $Hdpd] with ⟨%o', %hb, Hdp, Hdback⟩
  imod machineClockLb_min with #Hmclk
  icases isBackendG_cmtInvE G γ P W Pk b Pr $$ Hb with ⟨-, %path, %hns⟩
  replace hCommit := bbolt.kvGlue_Tx__Commit_kvM hCommit md
  icases isBackendG_bt G γ P W Pk b t Pr $$ [Hb Ht] with
    ⟨%db0, %lg, %h, %Pkh0, %Sv0, %HkC0, #Hbe, #Hlg, #Hlgn, #-, #-, #-, #-, #-, #-, %HP⟩
  · iframe #
  icases isBackendG_b G γ P W Pk b Pr $$ Hb with ⟨%t', %rt, %db1, %lg', #-, #-, #-, #-, #Hmi, #-⟩
  ihave #Hbc := isBackendG_beginCtx G γ P W Pk b Pr $$ Hb
  ihave Hi : (backendInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨⟨%h1, #Hg1, #Hs1⟩, ⟨%h2, #Hg2, #Hs2⟩, ⟨%h3, #Hg3, #Hs3⟩, ⟨%h4, #Hg4, #Hs4⟩, -⟩
  unfold histSpec
  unfold btW
  icases Hw with ⟨Htxf, Hpend, Hwtx⟩
  icases ownWTx_live st.tx st.nm st.C st.S $$ Hwtx with ⟨%Tw, Hlive, Hback⟩
  icases persistent_entails_right (txLive_nonnull st.tx st.nm 1 Tw) $$ Hlive with ⟨%Hnn, Hlive⟩
  ihave Hwtx := Hback $$ Hlive
  wp_auto
  rw [decide_eq_false Hnn]
  wp_auto_lc 1
  irename Hlc1 => Hlc
  by_cases hA : st.pend = W64 0 ∧ stop = false
  · obtain ⟨hA1, rfl⟩ := hA
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hsp with ⟨Hi, #Hlb⟩
    have hSC' := hSC hA1
    rw [hSC']
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    imod cmt_arm_noopM γ P W Pk Pkh Pr db path st.nm st.C n F (by rw [← hSC']; exact hArm) hns md $$ [$Hcmt $Hown $Hopn $Hi $Hlb] Hnc with ⟨Hnc, Hown, Hopn, Hi, #Hlb'⟩
    imod cmt_syncM γ P W Pk Pkh Pr st.tx db st.nm st.C st.C st.C md $$ [$Hcmt $Htag $Hopn $Hown $Hwtx] Hnc with ⟨Hnc, Hopn, Hown, Hwtx, #Hsyn⟩
    imodintro
    iframe Hnc
    rw [hA1]
    wp_auto
    ihave Hdpd := Hdback $$ %o' %hb Hdp
    iapply HΦ
    iframe Hmu Hdpd
    ileft
    iframe
    iframe #
    ipureintro
    first | exact ⟨rfl, rfl⟩ | exact ⟨hA1, rfl⟩ | simp [hA1]
  have Hnot := hA
  wp_if_destruct
  · cases stop
    · exact absurd ⟨Hif, rfl⟩ hA
    try wp_auto
    wp_apply (time.wp_Now _) $$ [$Hmclk] as %start -
    wp_apply (hCommit db st.tx γ P W Pk Pkh Pr Hk path true st.nm st.C st.S n F hArm hns o' (dlR P st.dl) hb hMk) $$ [$Hown $Htxdb $Hwtx $Hcmt $HfkS $Hopn $Hsp $Hcert $Hlc $Hdp]
      as %err ⟨#Hdone, Hr⟩
    wp_apply (hStats st.tx) $$ [$Hdone] as %s1 -
    wp_apply hSeconds as %f1 -
    wp_apply Hs1
    wp_apply (hStats st.tx) $$ [$Hdone] as %s2 -
    wp_apply hSeconds as %f2 -
    wp_apply Hs2
    wp_apply (hStats st.tx) $$ [$Hdone] as %s3 -
    wp_apply hSeconds as %f3 -
    wp_apply Hs3
    wp_apply (time.wp_Since _) $$ [$Hmclk] as %d -
    wp_apply hSeconds as %f4 -
    wp_apply Hs4
    wp_apply (wp_commitsAdd b (W64 1)) $$ [$Hmi] as %nc -
    icases Hr with (⟨%Herr, ⟨%o'', %hb'', Hdp⟩, Hown, Hwr, Hx⟩ | ⟨%Herr, #Hee⟩)
    · subst Herr
      ihave Hdpd := Hdback $$ %o'' %hb'' Hdp
      wp_auto
      try wp_auto
      iapply HΦ
      iframe Hmu Hdpd
      iright
      iframe Hown Hpend
      isplitr
      · ipureintro; exact Hnot
      iexists _
      iframe Htxf
      simp only [↓reduceIte]
      icases Hx with ⟨#Hbs, Hso, HF⟩
      iframe Hbs HF
      iexists md.tagOf
      iframe Htag Hso
    · rcases err with ei | _
      · wp_auto
        wp_apply hError as %f %hf
        wp_apply wp_slice_literal
        try (isplitr; (ipureintro; rfl))
        try iintro %_ ⟨Hfs, -⟩
        try wp_auto
        wp_apply hFatal lg $$ [Hfs] as %v Hf
        · iframe Hlgn
          subst hf
          zap_fields_ok Hfs
        iexfalso
        iexact Hf
      · exact absurd rfl Herr
  · try wp_auto
    wp_apply (time.wp_Now _) $$ [$Hmclk] as %start -
    wp_apply (hCommit db st.tx γ P W Pk Pkh Pr Hk path stop st.nm st.C st.S n F hArm hns o' (dlR P st.dl) hb hMk) $$ [$Hown $Htxdb $Hwtx $Hcmt $HfkS $Hopn $Hsp $Hcert $Hlc $Hdp]
      as %err ⟨#Hdone, Hr⟩
    wp_apply (hStats st.tx) $$ [$Hdone] as %s1 -
    wp_apply hSeconds as %f1 -
    wp_apply Hs1
    wp_apply (hStats st.tx) $$ [$Hdone] as %s2 -
    wp_apply hSeconds as %f2 -
    wp_apply Hs2
    wp_apply (hStats st.tx) $$ [$Hdone] as %s3 -
    wp_apply hSeconds as %f3 -
    wp_apply Hs3
    wp_apply (time.wp_Since _) $$ [$Hmclk] as %d -
    wp_apply hSeconds as %f4 -
    wp_apply Hs4
    wp_apply (wp_commitsAdd b (W64 1)) $$ [$Hmi] as %nc -
    icases Hr with (⟨%Herr, ⟨%o'', %hb'', Hdp⟩, Hown, Hwr, Hx⟩ | ⟨%Herr, #Hee⟩)
    · subst Herr
      ihave Hdpd := Hdback $$ %o'' %hb'' Hdp
      wp_auto
      cases stop
      · try wp_auto
        simp only [Bool.false_eq_true, ↓reduceIte]
        icases Hx with ⟨Hopn, HF, #Hlb'⟩
        iapply wp_ncfupd_post _ _ rfl
        wp_apply (hBegin γ.db st.nm b db st.S true) $$ [$Hmu $Hown Hwr] as %tx' ⟨Hmu, Hown, #Htxdb', Hwtx'⟩
        · iframe #
          simp only [↓reduceIte]
          iexact Hwr
        iintro Hnc
        imod cmt_syncM γ P W Pk Pkh Pr tx' db st.nm st.S st.S st.S md $$ [$Hcmt $Htag $Hopn $Hown $Hwtx'] Hnc with ⟨Hnc, Hopn, Hown, Hwtx', #Hsyn⟩
        imodintro
        iframe Hnc
        iapply HΦ
        iframe Hmu Hdpd
        iright
        iframe Hown Hpend
        isplitr
        · ipureintro; simpa using Hnot
        iexists _
        iframe Htxf
        iframe
        iframe #
      · try wp_auto
        iapply HΦ
        iframe Hmu Hdpd
        iright
        iframe Hown Hpend
        isplitr
        · ipureintro; exact Hnot
        iexists _
        iframe Htxf
        simp only [↓reduceIte]
        icases Hx with ⟨#Hbs, Hso, HF⟩
        iframe Hbs HF
        iexists md.tagOf
        iframe Htag Hso
    · rcases err with ei | _
      · wp_auto
        wp_apply hError as %f %hf
        wp_apply wp_slice_literal
        try (isplitr; (ipureintro; rfl))
        try iintro %_ ⟨Hfs, -⟩
        try wp_auto
        wp_apply hFatal lg $$ [Hfs] as %v Hf
        · iframe Hlgn
          subst hf
          zap_fields_ok Hfs
        iexfalso
        iexact Hf
      · exact absurd rfl Herr

/-- (#92 landing 2a) **The keep-open stop** (`defragNonBlocking`'s `unsafeCommit(true)`): bbolt's write transaction
committed whatever is pending, at an ordinary commit point (the registrations armed, the counter up), and nothing
begun. -/
private theorem commit_wp_keepOpenG
    (hCommit : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Commit_storage.spec (GF := GF) (hG := hG))
    (hStats : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Stats.spec (GF := GF) (hG := hG))
    (hSeconds : time.Duration.Seconds.spec (GF := GF) (hG := hG))
    (hError : zap.Error.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (b t db : Loc) (st : BSess)
    (n : Nat) (F : IProp GF) (md : BMode hlc GF) (hArm : armStep γ P W Pk γ.db.ns F st.S n)
    (hMk : mkStep P st.C st.S (dlR P st.dl)) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendG G γ P W Pk b Pr ∗ cmtInvMH γ P W Pk Pkh Pr md Hk ∗ bModeTag γ md.tagOf ∗
      bF go!"batchTx" b ↦□ t ∗ btW γ t st ∗ ownDBN db γ.db st.nm st.C ∗ txDB st.tx st.nm db ∗
      sync.ownRWMutex (bF go!"mu" b) (bmGuard γ.db b) ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ iprop(F ∗ cntLb γ n) ∗
      cmtCertR γ P W Pkh Pr F st.C st.S md Hk ∗ fkRd γ P (st.S, ⟨∅, W64 0⟩) ∗ dpdHalf γ P st ∗
      ⌜st.pend = W64 0 → st.S = st.C⌝ }}
    (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"commit")) (Val #true))
  {{ RET #(); sync.ownRWMutex (bF go!"mu" b) (bmGuard γ.db b) ∗ dpdHalf γ P st ∗ ownDBN db γ.db st.nm st.S ∗ pendOf t ↦ W64 0 ∗
      (∃ tx' : Loc, txFOf t ↦ tx') ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ (n + 1) ∗
      wrTok st.nm }} := by
  replace hStats := bbolt.kvGlue_Tx__Stats_kv hStats
  wp_start as ⟨#Hb, #Hcmt, #Htag, #Ht, Hw, Hown, #Htxdb, Hmu, Hopn, Hsp, Hcert, #HfkS, Hdpd, %hSC⟩
  icases dpdHalf_open γ P st md $$ [$Htag $Hdpd] with ⟨%o', %hb, Hdp, Hdback⟩
  imod machineClockLb_min with #Hmclk
  icases isBackendG_cmtInvE G γ P W Pk b Pr $$ Hb with ⟨-, %path, %hns⟩
  have hC := bbolt.kvGlue_Tx__Commit_kvM hCommit md db st.tx γ P W Pk Pkh Pr Hk path false st.nm st.C st.S n F
    hArm hns o' (dlR P st.dl) hb hMk
  simp only [Bool.false_eq_true, ↓reduceIte] at hC
  icases isBackendG_bt G γ P W Pk b t Pr $$ [Hb Ht] with
    ⟨%db0, %lg, %h, %Pkh0, %Sv0, %HkC0, #Hbe, #Hlg, #Hlgn, #-, #-, #-, #-, #-, #-, %HP⟩
  · iframe #
  icases isBackendG_b G γ P W Pk b Pr $$ Hb with ⟨%t', %rt, %db1, %lg', #-, #-, #-, #-, #Hmi, #-⟩
  ihave Hi : (backendInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨⟨%h1, #Hg1, #Hs1⟩, ⟨%h2, #Hg2, #Hs2⟩, ⟨%h3, #Hg3, #Hs3⟩, ⟨%h4, #Hg4, #Hs4⟩, -⟩
  unfold histSpec
  unfold btW
  icases Hw with ⟨Htxf, Hpend, Hwtx⟩
  icases ownWTx_live st.tx st.nm st.C st.S $$ Hwtx with ⟨%Tw, Hlive, Hback⟩
  icases persistent_entails_right (txLive_nonnull st.tx st.nm 1 Tw) $$ Hlive with ⟨%Hnn, Hlive⟩
  ihave Hwtx := Hback $$ Hlive
  wp_auto
  rw [decide_eq_false Hnn]
  wp_auto_lc 1
  irename Hlc1 => Hlc
  wp_if_destruct
  all_goals
    try wp_auto
    wp_apply (time.wp_Now _) $$ [$Hmclk] as %start -
    wp_apply hC $$ [$Hown $Htxdb $Hwtx $Hcmt $HfkS $Hopn $Hsp $Hcert $Hlc $Hdp] as %err ⟨#Hdone, Hr⟩
    wp_apply (hStats st.tx) $$ [$Hdone] as %s1 -
    wp_apply hSeconds as %f1 -
    wp_apply Hs1
    wp_apply (hStats st.tx) $$ [$Hdone] as %s2 -
    wp_apply hSeconds as %f2 -
    wp_apply Hs2
    wp_apply (hStats st.tx) $$ [$Hdone] as %s3 -
    wp_apply hSeconds as %f3 -
    wp_apply Hs3
    wp_apply (time.wp_Since _) $$ [$Hmclk] as %d -
    wp_apply hSeconds as %f4 -
    wp_apply Hs4
    wp_apply (wp_commitsAdd b (W64 1)) $$ [$Hmi] as %nc -
    icases Hr with (⟨%Herr, ⟨%o'', %hb'', Hdp⟩, Hown, Hwr, Hx⟩ | ⟨%Herr, #Hee⟩)
    · subst Herr
      ihave Hdpd := Hdback $$ %o'' %hb'' Hdp
      wp_auto
      try wp_auto
      iapply HΦ
      iframe Hmu Hdpd Hown Hpend Hwr Hx
      iexists _
      iframe Htxf
    · rcases err with ei | _
      · wp_auto
        wp_apply hError as %f %hf
        wp_apply wp_slice_literal
        try (isplitr; (ipureintro; rfl))
        try iintro %_ ⟨Hfs, -⟩
        try wp_auto
        wp_apply hFatal lg $$ [Hfs] as %v Hf
        · iframe Hlgn
          subst hf
          zap_fields_ok Hfs
        iexfalso
        iexact Hf
      · exact absurd rfl Herr

theorem backend.batchTx.commit.wp_proofG
    (hCommit : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Commit_storage.spec (GF := GF) (hG := hG))
    (hStats : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Stats.spec (GF := GF) (hG := hG))
    (hSeconds : time.Duration.Seconds.spec (GF := GF) (hG := hG))
    (hError : zap.Error.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (hBegin : backend.backend.begin.spec (GF := GF) (hG := hG)) :
    backend.batchTx.commit.specG (GF := GF) (hG := hG) := by
  intro G γ P W Pk Pkh Pr Hk b t db st stop n F md kp hArm hMk
  have h0 := commit_wp_proofG0 hCommit hStats hSeconds hError hFatal hBegin G γ P W Pk Pkh Pr Hk b t db st stop n F md
    hArm hMk
  cases stop
  · simp only [Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    exact h0
  cases kp
  · simp only [Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    exact h0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro %Φ Hpre HΦ
    iapply (commit_wp_keepOpenG hCommit hStats hSeconds hError hFatal G γ P W Pk Pkh Pr Hk b t db st n F md hArm hMk)
      $$ Hpre
    inext
    iintro ⟨Hmu, Hdpd, Hown, Hpend, ⟨%tx', Htxf⟩, Hx⟩
    iapply HΦ
    iframe Hmu Hdpd
    iright
    iframe Hown Hpend Hx
    isplitr
    · ipureintro; intro h; cases h.2
    iexists tx'
    iframe Htxf

theorem backend.batchTx.commit.wp_proof
    (hCommit : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Commit_storage.spec (GF := GF) (hG := hG))
    (hStats : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Stats.spec (GF := GF) (hG := hG))
    (hSeconds : time.Duration.Seconds.spec (GF := GF) (hG := hG))
    (hError : zap.Error.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (hBegin : backend.backend.begin.spec (GF := GF) (hG := hG)) :
    backend.batchTx.commit.spec (GF := GF) (hG := hG) := by
  intro γ P W Pk Pkh Pr Hk b t db st stop n F md kp hArm hMk
  iintro %Φ ⟨#Hpkg, #Hb, #Hcmt, #Htag, #Ht, Hw, Hown, #Htxdb, Hmu, Hopn, Hsp, Hcert, #HfkS, Hdpd, %hSC⟩ HΦ
  iapply (backend.batchTx.commit.wp_proofG hCommit hStats hSeconds hError hFatal hBegin
      (fun _ => iprop(True)) γ P W Pk Pkh Pr Hk b t db st stop n F md kp hArm hMk)
    $$ [Hw Hown Hmu Hopn Hsp Hcert Hdpd] HΦ
  iframe Hpkg Hcmt Htag Ht Hw Hown Htxdb Hmu Hopn Hsp Hcert HfkS Hdpd
  isplitr
  · iapply isBackendG_of_true $$ Hb
  · ipureintro; exact hSC

end proof

end EtcdGrove
end Perennial
