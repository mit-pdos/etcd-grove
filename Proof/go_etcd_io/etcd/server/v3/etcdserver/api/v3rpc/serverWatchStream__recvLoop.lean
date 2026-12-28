/-
Proof of the spec of the same name (the watch slice's unit W-S). Lean-first (no Rocq counterpart).
Over mvcc's API (2026-11-05): the stream's `Watch`, `Rev`, `Cancel` and `RequestProgressAll`
contracts (through `shapes.law`), with the updates `WatchApi.watch_au`, `rev_au`, `cancel_au`.
-/
module

public import Proof.AbstractBullets
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.serverWatchStream__recvLoop
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.serverWatchStream__isWatchPermitted
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.serverWatchStream__newResponseHeader
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.FiltersFromRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.filterNoPut
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.filterNoDelete
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Tracer__Start
public import Spec.go_opentelemetry_io.otel.trace.WithAttributes
public import Spec.go_opentelemetry_io.otel.attribute.String
public import Spec.go_opentelemetry_io.otel.attribute.Int64
public import Spec.go_opentelemetry_io.otel.attribute.Bool
public import Spec.errors.Is
public import Spec.go_uber_org.zap.Logger__Error
public import Spec.go_uber_org.zap.Error
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvWatch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchIface
public import Proof.go_etcd_io.raft.v3.FrameH
public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.StartLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchReasons
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchIfaceU
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchStreamU

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -9% of this module's CPU (2026-12-21; notes/STATUS.md, "Build performance (2026-12-21)").
set_option abstractBullets 20

-- Build speed: the unused-variables linter cost 1.3s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

set_option hygiene false in
/-- `sws.watchStream.Rev()` (its update `rev_au`, nothing learned), into `%rv`. -/
macro "ws_rev" : tactic => `(tactic| (
  ihave Hrau := v3rpc.rev_au hP r.W r.srv.wsl $$ HW
  wp_apply (hRev r.W.γm r.ι (fun _ => iprop(True))) $$ [$(frameH `Hrdr) $(frameH `Hrau)] as %rv ⟨Hrdr, -⟩
  · iframe #))

set_option hygiene false in
/-- `e.Error()` of an error whose `Error()` returns `m` on every call (`errorMsgIs e m` as `Hm`): `m`. -/
macro "err_msg_is" e:term:max Hm:ident : tactic => `(tactic| (
  wp_bind (App (Val #(methods ($e).ty go!"Error" ($e).v)) (Val #()))
  iunfold go_etcd_io.etcd.cache.v3.errorMsgIs at $Hm:ident
  iapply $Hm:ident
  inext))

set_option hygiene false in
/-- The receive loop's next iteration: the invariant back (the request recorded, the control
stream's producer at its sends). -/
macro "recv_next" : tactic => `(tactic| (
  wp_for_post
  iframe HΦ HRD Hrdr sws «$res0»
  iexists _, _
  iframe Hrt Hprod Hpool))

set_option hygiene false in
/-- The receive loop's return of `nil`. -/
macro "recv_ret_nil" : tactic => `(tactic| (
  wp_for_post
  iapply HΦ
  iframe Hrdr HRD
  isplitr
  · ileft; ipureintro; rfl
  iexists _; iexact Hprod))

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **The filter functions of a request implement its filter predicates** (I-W): each one's spec
(`filterNoPut`, `filterNoDelete`) is mvcc's `filterSpec` of its predicate. -/
theorem v3rpc.filterSpecs_funcs (hNP : v3rpc.filterNoPut.spec (GF := GF) (hG := hG))
    (hND : v3rpc.filterNoDelete.spec (GF := GF) (hG := hG)) (fl : List w32) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ⊢
      [∗list] x ∈ (v3rpc.filterFuncs fl).zip (v3rpc.filterPreds fl), mvcc.filterSpec x.1 x.2 := by
  induction fl with
  | nil =>
    iintro -
    simp only [v3rpc.filterFuncs, v3rpc.filterPreds, List.filterMap_nil, List.zip_nil_left]
    iapply BigSepL.bigSepL_nil.2; iempintro
  | cons ft fl ih =>
    iintro #Hpk
    ihave #Hih := ih $$ Hpk
    by_cases h0 : ft = W32 0
    · have e1 : v3rpc.filterFuncs (ft :: fl) =
          functions v3rpc.filterNoPut [] :: v3rpc.filterFuncs fl := by
        subst h0; simp only [v3rpc.filterFuncs, v3rpc.filterPreds, v3rpc.filterPred, List.filterMap_cons, ↓reduceIte]
      have e2 : v3rpc.filterPreds (ft :: fl) = (fun ev => !ev.del) :: v3rpc.filterPreds fl := by
        subst h0; simp only [v3rpc.filterFuncs, v3rpc.filterPreds, v3rpc.filterPred, List.filterMap_cons, ↓reduceIte]
      rw [e1, e2, List.zip_cons_cons]
      iapply BigSepL.bigSepL_cons.2
      isplitr
      · iunfold mvcc.filterSpec
        iintro !> %e %ev %Φ' !> Hev HΦ'
        wp_apply (hNP e ev) $$ [$Hev] as %b %hb
        iapply HΦ'
        ipureintro; exact hb
      · iexact Hih
    · by_cases h1 : ft = W32 1
      · have e1 : v3rpc.filterFuncs (ft :: fl) =
            functions v3rpc.filterNoDelete [] :: v3rpc.filterFuncs fl := by
          subst h1; simp only [v3rpc.filterFuncs, v3rpc.filterPreds, v3rpc.filterPred, List.filterMap_cons, ↓reduceIte, h0]
        have e2 : v3rpc.filterPreds (ft :: fl) = (fun ev => ev.del) :: v3rpc.filterPreds fl := by
          subst h1; simp only [v3rpc.filterFuncs, v3rpc.filterPreds, v3rpc.filterPred, List.filterMap_cons, ↓reduceIte, h0]
        rw [e1, e2, List.zip_cons_cons]
        iapply BigSepL.bigSepL_cons.2
        isplitr
        · iunfold mvcc.filterSpec
          iintro !> %e %ev %Φ' !> Hev HΦ'
          wp_apply (hND e ev) $$ [$Hev] as %b %hb
          iapply HΦ'
          ipureintro; exact hb
        · iexact Hih
      · have e1 : v3rpc.filterFuncs (ft :: fl) = v3rpc.filterFuncs fl := by
          simp only [v3rpc.filterFuncs, v3rpc.filterPreds, v3rpc.filterPred, List.filterMap_cons, ↓reduceIte, h0, h1]
        have e2 : v3rpc.filterPreds (ft :: fl) = v3rpc.filterPreds fl := by
          simp only [v3rpc.filterFuncs, v3rpc.filterPreds, v3rpc.filterPred, List.filterMap_cons, ↓reduceIte, h0, h1]
        rw [e1, e2]
        iexact Hih

theorem v3rpc.filterFuncs_length (fl : List w32) :
    (v3rpc.filterFuncs fl).length = (v3rpc.filterPreds fl).length := by
  induction fl with
  | nil => rfl
  | cons ft fl ih =>
    unfold v3rpc.filterFuncs v3rpc.filterPreds at *
    by_cases h0 : ft = W32 0
    · subst h0; simp only [v3rpc.filterFuncs, v3rpc.filterPreds, v3rpc.filterPred, List.filterMap_cons, ↓reduceIte, List.length_cons, ih]
    · by_cases h1 : ft = W32 1
      · subst h1; simp only [v3rpc.filterFuncs, v3rpc.filterPreds, v3rpc.filterPred, List.filterMap_cons, ↓reduceIte, h0, List.length_cons, ih]
      · simp only [v3rpc.filterFuncs, v3rpc.filterPreds, v3rpc.filterPred, List.filterMap_cons, ↓reduceIte, h0, h1, ih]

/-- The receiver's token knows the request at each position it received. -/
theorem v3rpc.srvRecvTok_upAtW (γ : v3rpc.StreamNames) (L : List v3rpc.WatchReqM) (m : v3rpc.WatchReqM) :
    v3rpc.srvRecvTok (GF := GF) (Req := v3rpc.pbWatchRequestU) γ (L ++ [m]) ⊢
      v3rpc.srvRecvTok (Req := v3rpc.pbWatchRequestU) γ (L ++ [m]) ∗ v3rpc.upAtW γ L.length m := by
  rw [v3rpc.upAtW_eq_upAt]
  exact srvRecvTok_upAt (Req := v3rpc.pbWatchRequestU) γ L m

/-- The answer token of the request received at position `L.length`. -/
theorem v3rpc.ansPool_mint_snoc (γa : GName) (L : List v3rpc.WatchReqM) (m : v3rpc.WatchReqM) :
    v3rpc.ansPool (GF := GF) γa L.length ⊢
      |==> (v3rpc.ansPool γa (L ++ [m]).length ∗ v3rpc.ansTok γa L.length) := by
  rw [List.length_append, List.length_singleton]
  exact v3rpc.ansPool_mint γa L.length

/-- `errors.Is(err, target)` of an error the apply package describes (`applyErrIs`) and a
pointer-leaf target: some boolean. -/
theorem v3rpc.wp_Is_applyErr (hIs : errors.Is.spec (GF := GF) (hG := hG)) (err : GoInterface)
    (e : GoInterfaceOk) (he : errLeaf e) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.errors ∗ applyErrIs err }}
      (App (App (Val (@! _root_.Perennial.errors.Is)) (Val #err)) (Val #(GoInterface.ok e)))
    {{ (b : Bool), RET #b; True }} := by
  iintro %Φ ⟨#Hpkg, #Herr⟩ HΦ
  ihave #HIsT := applyErrIs_tree err $$ Herr
  ihave ⟨%S, %M, #Ht, %HS⟩ := HIsT $$ %(GoInterface.ok e)
  iapply hIs S M err (GoInterface.ok e) (fun tii h => by cases h; exact he.1)
    (HS.2 (fun tii h => by cases h; exact he.1))
  · iframe #; ipureintro; exact HS.1
  iintro !> %b -
  iapply HΦ
  itrivial

set_option hygiene false in
/-- A refused create's response (`Created` and `Canceled`, watch id `-1`, `CancelReason = msg`) sent on
`sws.ctrlStream`, or the return on `sws.closec`: after a negative start revision (the compacted
response), the watcher's creation refused and permission denied (`msg` the reason, `hl` its length bound and its UTF-8 validity). -/
local macro "create_refused" msg:term:max hl:term:max : tactic => `(tactic| (
    wp_auto_lc 3
    irename «$r0» => Hwr
    let m : v3rpc.WatchRespM := ⟨⟨r.srv.cid, r.srv.mid, rv, t, ld⟩, W64 (-1), true, true, 0,
      $msg, false, [], none⟩
    ihave Hmsg : iprop(|={⊤}=> (v3rpc.pbWatchResponseU (GF := GF)).send «$r0_ptr» m) $$ [Hwr]
    · iapply (v3rpc.pbWatchResponseU_send_ctrl «$r0_ptr»
        (etcdserverpb.WatchResponse.mk _ h _ _ _ _ _ _ slice.nil slice.nil _) hc m rfl rfl rfl Hhc.2 Hhc.1
        rfl rfl rfl rfl rfl rfl (And.right $hl))
      iframe Hwr Hh
    imod Hmsg with #Hmsg
    wp_apply_core chan.wp_select_blocking
    iapply BigAndL.bigAndL_cons.2
    isplit
    · -- `sws.ctrlStream <- wr`
      simp only [chan.blockingClausePre]
      iexists (Loc), inferInstance, inferInstance, inferInstance, inferInstance, r.ctrl,
        r.γctrl.chanName, «$r0_ptr»
      isplit
      · ipureintro; exact ⟨rfl, rfl⟩
      isplit
      · iunfold isSpsc at Hspsc; icases Hspsc with ⟨$, -⟩
      iapply spsc_send_au r.γctrl r.ctrl _ _ sent «$r0_ptr» _ $$ Hspsc [$(frameH `Hlc1) $(frameH `Hlc2) $(frameH `Hlc3)] [Hprod Hans]
      · iframe Hprod
        iunfold v3rpc.ctrlP
        iexists m
        iframe Hmsg
        isplitr
        · ipureintro; exact ⟨rfl, rfl, rfl⟩
        isplitr
        · ipureintro; exact And.left $hl
        iunfold v3rpc.ctrlOk
        iexists L.length, (.create c)
        iframe Hat Hans
        isplitr
        · ipureintro
          first
            | simp [v3rpc.ctrlAnswers, m]; done
            | exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
        simp only [v3rpc.ctrlWatcher, m, ↓reduceIte]
        itrivial
      iintro !> Hprod
      wp_auto
      recv_next
    iapply BigAndL.bigAndL_cons.2
    isplit
    · -- `<-sws.closec`: return
      simp only [chan.blockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, r.cc, r.γcc
      isplit
      · ipureintro; rfl
      isplit
      · iapply ownBroadcastChan_is_chan $$ Hcc
      iapply broadcast_chan_receive _ _ _ _ _ $$ Hcc
      iintro -
      wp_auto
      recv_ret_nil
    iapply BigAndL.bigAndL_nil.2
    itrivial
  ))

set_option maxHeartbeats 0 in
theorem v3rpc.serverWatchStream.recvLoop.wp_proof
    (hShapes : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hP : mvcc.api.persistent.law (GF := GF) (hG := hG))
    (hPerm : v3rpc.serverWatchStream.isWatchPermitted.spec (GF := GF) (hG := hG))
    (hHdr : v3rpc.serverWatchStream.newResponseHeader.spec (GF := GF) (hG := hG))
    (hFil : v3rpc.FiltersFromRequest.spec (GF := GF) (hG := hG))
    (hNP : v3rpc.filterNoPut.spec (GF := GF) (hG := hG))
    (hND : v3rpc.filterNoDelete.spec (GF := GF) (hG := hG))
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hStart : traceutil.Tracer.Start.spec (GF := GF) (hG := hG))
    (hWA : trace.WithAttributes.spec (GF := GF) (hG := hG))
    (hAStr : «attribute».String.spec (GF := GF) (hG := hG))
    (hAI64 : «attribute».Int64.spec (GF := GF) (hG := hG))
    (hABool : «attribute».Bool.spec (GF := GF) (hG := hG))
    (hZErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hEE : rpctypes.EtcdError.Error.spec (GF := GF) (hG := hG))
    (hSprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (hCodeStr : codes.Code.String.spec (GF := GF) (hG := hG)) :
    v3rpc.serverWatchStream.recvLoop.spec (GF := GF) (hG := hG) := by
  intro sws r Up Dn st ci tok cd L0 sent0
  have := v3rpc.swsIs_persistent (GF := GF) hP
  wp_start as ⟨#Hsws, Hrt, Hprod, Hpool, HRD, Hrdr⟩
  have : ∀ ws γ ι, Persistent (mvcc.api.isMvccWatchStream (GF := GF) ws γ ι) := hP.2.1
  have : ∀ ι n, Persistent (mvcc.api.wsSentLb (GF := GF) ι n) := hP.2.2.1
  have := v3rpc.srvWOk_persistent hP r.W r.srv.wsl v3rpc.wsN
  ihave #Hsws' := Hsws
  iunfold v3rpc.swsIs at Hsws'
  icases Hsws' with ⟨%Hnn, #Hzl, #Flg, #Fcid, #Fmid, #Fmrb, #Fsg, #Fwa, #Fag, #Fst, #Fws, #Fctrl, #Fpm,
    #Fvm, #Ffm, #Fcc, #Hsrv, #Hstream, #HtokC, #Hspec, #Haux, #Hup, #Hwstream, #Hinv, #HW, #Hspsc, #Hcc,
    #Hmu⟩
  iunfold v3rpc.wsInv at Hinv
  ihave %Hsh := hShapes.2.2.2 r.ws r.W.γm r.ι $$ Hwstream
  obtain ⟨wsty, wsv, hws, hWatch, -, -, hRPA, hCancel, -, hRev⟩ := Hsh
  -- the stream's calls at a reader token of the store (`revRd_false`)
  replace hWatch := fun γ' ι' => hWatch γ' ι' false
  replace hRPA := fun γ' ι' => hRPA γ' ι' false
  replace hRev := fun γ' ι' => hRev γ' ι' false
  simp only [mvcc.api.revRd_false] at hWatch hRPA hRev
  rw [hws]
  ihave #Hstream' := Hstream
  iunfold v3rpc.srvStreamIs at Hstream'
  icases Hstream' with ⟨%si, %Hsi, #HRecv, #HSend, #HCtx, #Hctxw, #Hlibc, #Hspanc, -⟩
  iunfold v3rpc.upOk at Hup
  iunfold v3rpc.watchSrvOk at Hsrv
  icases Hsrv with ⟨#Hrso, #Hauth, #Hvars, #Htag, #HaLb⟩
  iunfold v3rpc.watchVars at Hvars
  icases Hvars with ⟨#Heof, #Hwpv⟩
  iunfold v3rpc.watchPkgVars at Hwpv
  icases Hwpv with ⟨#HeInv, #HeOld, #HeEmpty, #HeDenied, #HeEWR, #HeDup, #HmCompacted,
    #HmInv, #HmOld, #HmEmpty, #HmDenied, #HmWC, #HstreamF, #Hh1, #Hh2, #Hh3, #Hh4, #Htracer,
    #Hcanc, #Hguard⟩
  iunfold v3rpc.eofVar at Heof
  icases Heof with ⟨%eofE, #HeofG, %HeofL, #HeofM⟩
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Pmvcc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
  · iPkgInit
  ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  icases Htracer with ⟨%tr, #Htrg⟩
  iunfold errVarLeaf at HeEWR HeDup
  icases HeEWR with ⟨%eEWR, #HeEWRg, -, #HeEWRm⟩
  icases HeDup with ⟨%eDup, #HeDupg, -, #HeDupm⟩
  iunfold errVarLeaf at HeInv HeOld HeEmpty HeDenied
  icases HeInv with ⟨%aInv, #HaInvg, %HaInvL, -⟩
  icases HeOld with ⟨%aOld, #HaOldg, %HaOldL, -⟩
  icases HeEmpty with ⟨%aEmp, #HaEmpg, %HaEmpL, -⟩
  icases HeDenied with ⟨%aDen, #HaDeng, %HaDenL, -⟩
  iunfold v3rpc.msgErrVar at HmCompacted HmInv HmOld HmEmpty HmDenied
  icases HmCompacted with ⟨%eC, #HeCg, -⟩
  icases HmInv with ⟨%eInv, #HeInvg, -⟩
  icases HmOld with ⟨%eOld, #HeOldg, -⟩
  icases HmEmpty with ⟨%eEmp, #HeEmpg, -⟩
  icases HmDenied with ⟨%eDen, #HeDeng, -⟩
  -- (#81 W6) the reasons a refused create carries are short (`v3rpc.watchReasons`)
  ihave #Pfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Pcodes : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.codes $$ []
  · iPkgInit
  ihave #Prpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave Hrs := v3rpc.watchReasons hEE hSprintf hCodeStr $$ []
  · iframe #
  icases Hrs with ⟨#RC, #RIT, #ROR, #RUE, #RPD, #REW⟩
  iunfold v3rpc.reasonVar at RC RIT ROR RUE RPD REW
  ihave ⟨%mC, #HmC, %HlC⟩ := RC $$ HeCg
  ihave ⟨%mInv, #HmInv', %HlInv⟩ := RIT $$ HeInvg
  ihave ⟨%mOld, #HmOld', %HlOld⟩ := ROR $$ HeOldg
  ihave ⟨%mEmp, #HmEmp', %HlEmp⟩ := RUE $$ HeEmpg
  ihave ⟨%mDen, #HmDen', %HlDen⟩ := RPD $$ HeDeng
  wp_auto
  ihave Hinv : iprop(∃ (L : List v3rpc.WatchReqM) (sent : List Loc),
      "Hrt" ∷ v3rpc.srvRecvTok (Req := v3rpc.pbWatchRequestU) r.γs L ∗
      "Hprod" ∷ spscProducer r.γctrl sent ∗
      "Hpool" ∷ v3rpc.ansPool r.γa L.length) $$ [Hrt Hprod Hpool]
  · iexists L0, sent0; iframe
  wp_for Hinv
  rw [Hsi]
  wp_apply HRecv $$ Hrt as %req %err Hrr
  icases Hrr with (⟨%Herr, %m, Hreq, HUp, Hrt⟩ | ⟨#Heofi, %Hne, Hrt, #Hcl⟩ |
    ⟨%Hne, #Hse, #Hso, -⟩)
  · -- a request
    subst Herr
    imod v3rpc.ansPool_mint_snoc r.γa L m $$ Hpool with ⟨Hpool, Hans⟩
    wp_apply hIs (· = GoInterface.nil) (fun _ => False) GoInterface.nil (GoInterface.ok eofE)
      (fun tii h => by cases h; exact HeofL.1.1) (by intro ii tii h; cases h) $$ [] as %b -
    · iframe #
      isplitl
      · iintro !> %ii %h; cases h
      · ipureintro; rfl
    wp_if_destruct
    rotate_left
    · wp_for_post
      iapply HΦ
      isplitr
      · ileft; ipureintro; rfl
      iframe Hrdr HRD
      iexists sent; iexact Hprod
    imod v3rpc.pbWatchRequestU_recv_view req m $$ Hreq with Hreq
    iunfold v3rpc.watchReqRecv at Hreq
    icases Hreq with ⟨%u, #Hu, Hm⟩
    rcases m with c | cid | _ | _
    · -- create
      ihave ⟨%Hok, #Hpub⟩ := Hup $$ HUp
      have Hwid0 : c.watchId = W64 0 := Hok
      ihave ⟨Hrt, #Hat⟩ := v3rpc.srvRecvTok_upAtW r.γs L (.create c) $$ Hrt
      icases Hm with ⟨%cr, Hon, Hcr⟩
      iunfold v3rpc.oneofCreate at Hon
      icases Hon with ⟨%w, %Hu', #Hw⟩
      subst Hu'
      iunfold v3rpc.createReqOwn at Hcr
      icases Hcr with ⟨%Hcrn, %ks, %es, %fs, Hks, #Hksv, Hes, #Hesv, #Hsr, #Hpn, #Hfs, #Hfsv, #Hpkvf,
        #Hwid, #Hfragf⟩
      wp_auto
      rw [decide_eq_false Hcrn.1]
      wp_auto
      ihave %Hkl := ownSlice_len $$ Hksv
      -- the key: `[]byte{0}` for an empty one
      wp_join iprop(∃ ks' : GoSlice, creq_ptr ↦ cr ∗
          structFieldRef etcdserverpb.WatchCreateRequest go!"Key" cr ↦ ks' ∗
          ks' ↦*□ (if c.key = [] then [W8 0] else c.key)) with [Hks creq] as ⟨%ks', creq, Hks, #Hksv'⟩
      · wp_apply wp_slice_literal (l := [W8 0])
        isplitr
        · ipureintro; rfl
        iintro %ksl ⟨Hk0, -⟩
        imod ownSlice_persist $$ Hk0 with #Hk0
        wp_auto
        wp_join_done
        iexists _
        iframe creq Hks
        have he : c.key = [] := by
          apply List.eq_nil_of_length_eq_zero; rw [Hkl.1, Hif]; rfl
        simp only [he, ↓reduceIte]
        iexact Hk0
      · iexists ks
        iframe Hks creq
        have hne : c.key ≠ [] := by
          intro h; rw [h] at Hkl; apply Hif; simp at Hkl; word
        simp only [hne, ↓reduceIte]
        iexact Hksv
      wp_if_destruct
      · -- a negative start revision: the compacted response
        ws_rev
        wp_apply (hHdr sws r Up Dn _ ci tok cd) $$ [] as %h ⟨%t, %ld, %hc, #Hh, %Hhc⟩
        · iframe #
        err_msg_is eC HmC
        create_refused mC HlC
      -- the permission check
      have hsr0 : 0 ≤ sint.Z c.startRev := by
        have := Hif; simp only [show sint.Z (W64 0) = 0 from rfl] at this; omega
      wp_apply hPerm sws r Up Dn _ ci tok cd cr ks' es (if c.key = [] then [W8 0] else c.key) c.rangeEnd
        (DFrac.own 1) (DFrac.own 1) c.bound $$ [$HRD $Hks $Hes] as %perr ⟨HRD, Hks, Hes, #Hperr, #Hcls, -⟩
      · iframe #
        ipureintro
        split
        · simp
        · exact Hcrn.2
      rcases perr with pi | _
      rotate_left
      · -- permitted
        wp_auto
        ihave %Hel := ownSlice_len $$ Hesv
        -- the range end: `nil` for an empty one
        wp_join iprop(∃ es1 : GoSlice,
            ⌜(c.rangeEnd = [] → es1 = slice.nil) ∧ (c.rangeEnd ≠ [] → es1 ≠ slice.nil)⌝ ∗
            creq_ptr ↦ cr ∗
            structFieldRef etcdserverpb.WatchCreateRequest go!"RangeEnd" cr ↦ es1 ∗ es1 ↦*□ c.rangeEnd)
          with [Hes creq] as ⟨%es1, %Hes1, creq, Hes, #Hesv1⟩
        · have he : c.rangeEnd = [] := by
            apply List.eq_nil_of_length_eq_zero; rw [Hel.1, Hif]; rfl
          iexists slice.nil
          isplitr
          · ipureintro; exact ⟨fun _ => rfl, fun h => absurd he h⟩
          iframe
          rw [he]
          iapply ownSlice_nil
        · iexists es
          isplitr
          · ipureintro
            constructor
            · intro h
              exfalso; apply Hif
              have h1 := Hel.1; rw [h] at h1
              simp only [List.length_nil] at h1
              have h2 := Hel.2
              unfold sint.nat at h1
              word
            · intro _ hnil; apply Hif; rw [hnil]; rfl
          iframe
          iframe #
        ihave %Hel1 := ownSlice_len $$ Hesv1
        -- the range end: `[]byte{}` (from the key on) for `"\x00"`
        wp_join iprop(∃ es2 : GoSlice,
            ⌜(c.rangeEnd = [] → es2 = slice.nil) ∧ (c.rangeEnd ≠ [] → es2 ≠ slice.nil)⌝ ∗
            creq_ptr ↦ cr ∗
            structFieldRef etcdserverpb.WatchCreateRequest go!"RangeEnd" cr ↦ es2 ∗
            es2 ↦*□ (if c.rangeEnd = [W8 0] then [] else c.rangeEnd))
          at next with [Hes creq] as ⟨%es2, %Hes2, creq, Hes, #Hesv2⟩
        · wp_if_destruct
          · have h0 : (0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z es1.len) := by
              rw [Hif]; decide
            rw [if_pos h0]
            obtain ⟨b, hb⟩ : ∃ b, c.rangeEnd = [b] := by
              rcases hre : c.rangeEnd with _ | ⟨b, _ | ⟨b', t⟩⟩
              · rw [hre] at Hel1; simp at Hel1; rw [Hif] at Hel1; exact absurd Hel1.1 (by decide)
              · exact ⟨b, rfl⟩
              · exfalso; rw [hre, Hif] at Hel1
                have h1 : sint.nat (W64 1) = 1 := rfl
                simp only [List.length_cons] at Hel1; omega
            wp_apply wp_load_slice_index es1 (sint.Z (W64 0)) c.rangeEnd DFrac.discard b (by decide)
              $$ [Hesv1] as -
            · iframe #; ipureintro; rw [hb]; rfl
            wp_if_destruct
            · wp_apply wp_slice_literal_nonnull (l := ([] : List w8))
              isplitr
              · ipureintro; rfl
              iintro %esl %Hesl ⟨He0, -⟩
              imod ownSlice_persist $$ He0 with #He0
              wp_auto
              wp_join_done
              iexists _
              iframe creq Hes
              isplitr
              · ipureintro
                refine ⟨fun h => absurd (hb.symm.trans h) (by simp), fun _ h => ?_⟩
                exact Hesl (congrArg GoSlice.ptr h)
              rw [hb, if_pos rfl]
              iexact He0
            · wp_join_done
              have hne : c.rangeEnd ≠ [W8 0] := by
                intro h; rw [hb] at h; simp at h; exact Hif h
              simp only [hne, ↓reduceIte]
              iexists es1
              isplitr
              · ipureintro; exact Hes1
              iframe
              iframe #
          · have hne : c.rangeEnd ≠ [W8 0] := by
              intro h; rw [h] at Hel1; apply Hif; simp at Hel1; word
            simp only [hne, ↓reduceIte]
            isplitr
            · itrivial
            iexists es1
            isplitr
            · ipureintro; exact Hes1
            iframe
            iframe #
        wp_apply hFil cr fs c.filters DFrac.discard $$ [] as %fsl ⟨-, Hfl⟩
        · iframe #
        imod ownSlice_persist $$ Hfl with #Hfl
        wp_bind (App (Val #(methods si.ty go!"Context" si.v)) (Val #()))
        iapply HCtx
        · itrivial
        iintro !> -
        wp_auto
        wp_apply wp_bytes_to_string ks' _ DFrac.discard $$ [] as -
        · iframe #
        wp_apply hAStr as %kv1 -
        wp_apply wp_bytes_to_string es2 _ DFrac.discard $$ [] as -
        · iframe #
        wp_apply hAStr as %kv2 -
        wp_apply hAI64 as %kv3 -
        wp_apply hABool as %kv4 -
        wp_apply hABool as %kv5 -
        wp_apply hABool as %kv6 -
        wp_apply wp_slice_literal (l := [kv1, kv2, kv3, kv4, kv5, kv6])
        isplitr
        · ipureintro; rfl
        iintro %kvsl -
        wp_auto
        wp_apply hWA as %opt -
        wp_apply wp_slice_literal (l := [opt])
        isplitr
        · ipureintro; rfl
        iintro %optsl -
        wp_auto
        -- (k8s 7f-4 item 7) the stream's context is a weak one: `Tracer.Start`'s second arm
        ihave #Hsvo : trace.spanValOk ci $$ []
        · iunfold context.libCtxOk at Hlibc
          icases Hlibc with ⟨-, -, -, #H⟩
          iexact H
        wp_apply (hStart tr ci cd _ _) $$ [] as %ctx' %sp ⟨⟨%vs, -, -⟩, -, -, -, -, #Hspw, -, -⟩
        · iframe #
        -- the stream's context's span is a span, and so is the traced context's
        ihave #Hspc := Hspw $$ Hspanc
        -- the filters: the request's (I-W)
        ihave #Hfi : mvcc.filtersImpl (GF := GF) fsl (v3rpc.filterPreds c.filters) $$ []
        · iunfold mvcc.filtersImpl
          iexists v3rpc.filterFuncs c.filters
          iframe Hfl
          isplitr
          · ipureintro; exact v3rpc.filterFuncs_length c.filters
          iapply v3rpc.filterSpecs_funcs hNP hND
          iframe #
        -- `Watch`'s update (O1): from the run's invariant and the server's peek
        ihave Hwau := v3rpc.watch_au (v3rpc.cancelQ r.γs) hP r.W r.srv.wsl r.ι r.γreg r.γtok r.γpk r.γcl
          (if c.key = [] then [W8 0] else c.key) (if c.rangeEnd = [W8 0] then [] else c.rangeEnd)
          es2 c.startRev c.prevKv c.filters $$ [Hinv HW]
        · iframe #
        rw [Hwid0]
        wp_apply (hWatch r.W.γm r.ι ctx' { cd with Values := vs } ks' es2 fsl
          (if c.key = [] then [W8 0] else c.key) (if c.rangeEnd = [W8 0] then [] else c.rangeEnd)
          (v3rpc.filterPreds c.filters)
          c.startRev (v3rpc.watchQ r.W r.ι r.γreg r.γtok r.γpk c.prevKv c.filters
            (if c.key = [] then [W8 0] else c.key)
            (if c.rangeEnd = [W8 0] then [] else c.rangeEnd) es2 c.startRev))
          $$ [$Hrdr $Hwau] as %id' %werr ⟨Hrdr, Hwres⟩
        · iframe #
          ipureintro; exact hsr0
        have Hid : c.watchId ≠ W64 0 → id' = c.watchId := fun h => absurd Hwid0 h
        -- the outcome: refused (the empty range's or the closed stream's error) or registered
        ihave Hout : iprop((typedPointsto (globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrEmptyWatcherRange)
              werr DFrac.discard) ∨
            (⌜werr = GoInterface.nil ∧ ((if c.rangeEnd = [W8 0] then [] else c.rangeEnd) = [] ∨
              go.GoStringLt (if c.key = [] then [W8 0] else c.key)
                (if c.rangeEnd = [W8 0] then [] else c.rangeEnd))⌝ ∗
              ∃ (σ : mvcc.api.MvccState) (i : v3rpc.RegInfo), v3rpc.regIs r.γreg id' i ∗
                v3rpc.idTok r.γtok id' ∗ v3rpc.pkIs r.γpk id' c.prevKv ∗ mvcc.api.wsSentLb r.ι i.k ∗
                r.W.histLb σ.log ∗
                ⌜σ.pending = none ∧ i.lo = mvcc.api.watchLo σ c.startRev ∧
                  i.rg.rg = mvcc.watchRangeOf (if c.key = [] then [W8 0] else c.key)
                    (if c.rangeEnd = [W8 0] then [] else c.rangeEnd) es2 c.startRev id' ∧
                  v3rpc.filterPreds i.rg.flt = v3rpc.filterPreds c.filters⌝)) $$ [Hwres]
        · icases Hwres with (⟨-, #Hge⟩ | ⟨%Hrng0, %σ, %S, HQ, Herr⟩)
          · ileft; iexact Hge
          iunfold v3rpc.watchQ at HQ
          by_cases hcl : S.closed = true
          · simp only [ite_eq_left hcl]
            ileft; iexact Herr
          · simp only [ite_eq_right hcl]
            icases Herr with %Herr
            iright
            isplitr
            · ipureintro
              exact ⟨Herr, Hrng0⟩
            iexists σ
            iexact HQ
        icases Hout with (#Hge | ⟨%Hwe, %σ, %i, #Hreg, Hidt, #Hpki, #Hk, Hlog, %Hi⟩)
        rotate_left
        · -- registered
          obtain ⟨Hwe, Hrng⟩ := Hwe
          subst Hwe
          obtain ⟨-, Hilo, Hirg, Hiflt⟩ := Hi
          wp_auto
          wp_apply sync.RWMutex.wp_Lock_guard (swsF sws go!"mu") (v3rpc.swsMu r.pm r.vm r.fm r.γpk) $$ []
            as ⟨Hlk, HP⟩
          · iframe #
          iunfold v3rpc.swsMu at HP
          icases HP with ⟨%PM, %VM, %FM, HPm, HVm, HFm, #Hvm⟩
          wp_join iprop(∃ PM' : GMap w64 Bool, ownMap r.pm (DFrac.own 1) PM' ∗ sws_ptr ↦ sws ∗
              id_ptr ↦ id' ∗ creq_ptr ↦ cr) at next with [HPm sws id creq]
              as ⟨%PM', HPm, sws, id, creq⟩
          · cases hpn : c.progressNotify
            · wp_auto
              wp_join_done
            · wp_auto
              wp_apply (wp_mapInsert go_etcd_io.etcd.server.v3.storage.mvcc.WatchID.ty r.pm PM id' true)
                $$ [$HPm] as HPm
              wp_join_done
          -- (k8s 7f-3b) `prevKV[id] = true` if the request asks for previous key-values
          wp_join iprop(∃ VM' : GMap w64 Bool, ownMap r.vm (DFrac.own 1) VM' ∗
              □ (∀ (id : w64) (b : Bool), ⌜VM' !! id = some b⌝ -∗ ⌜b = true⌝ ∗
                v3rpc.pkIs r.γpk id true) ∗
              sws_ptr ↦ sws ∗ id_ptr ↦ id' ∗ creq_ptr ↦ cr) at next with [HVm sws id creq]
              as ⟨%VM', HVm, #Hvm', sws, id, creq⟩
          · cases hpk : c.prevKv
            · wp_auto
              wp_join_done
              iexists VM
              iframe
              iframe #
            · wp_auto
              wp_apply (wp_mapInsert go_etcd_io.etcd.server.v3.storage.mvcc.WatchID.ty r.vm VM id' true)
                $$ [$HVm] as HVm
              wp_join_done
              iexists _
              iframe
              iintro !> %x %b %hb
              by_cases h : id' = x
              · subst h
                rw [show (<[id' := true]>VM) !! id' = some true from GMap.lookup_insert _ _ _] at hb
                cases (Option.some.inj hb)
                isplitr
                · ipureintro; rfl
                iexact Hpki
              · rw [show (<[id' := true]>VM) !! x = VM !! x from GMap.lookup_insert_ne _ _ h] at hb
                iapply Hvm $$ %x %b %hb
          -- (#101 item 11, I-W) `fragment[id] = true` if the request asks for fragments (the send
          -- loop then cuts the watch's responses with `sendFragments`; `swsMu` admits any entries)
          wp_join iprop(∃ FM' : GMap w64 Bool, ownMap r.fm (DFrac.own 1) FM' ∗ sws_ptr ↦ sws ∗
              id_ptr ↦ id') at next with [HFm sws id]
              as ⟨%FM', HFm, sws, id⟩
          · cases hfr : c.fragment
            · wp_auto
              wp_join_done
            · wp_auto
              wp_apply (wp_mapInsert go_etcd_io.etcd.server.v3.storage.mvcc.WatchID.ty r.fm FM id' true)
                $$ [$HFm] as HFm
              wp_join_done
          wp_apply sync.RWMutex.wp_Unlock_guard (swsF sws go!"mu") (v3rpc.swsMu r.pm r.vm r.fm r.γpk)
            $$ [$Hlk HPm HVm HFm]
          · iframe #
            inext
            iunfold v3rpc.swsMu
            iexists PM', VM', FM'
            iframe
            iframe #
          ws_rev
          wp_apply +noauto (hHdr sws r Up Dn _ ci tok cd) $$ [] as %h ⟨%t, %ld, %hc, #Hh, %Hhc⟩
          · iframe #
          wp_auto_lc 3
          irename «$r0» => Hwr
          let m : v3rpc.WatchRespM := ⟨⟨r.srv.cid, r.srv.mid, rv, t, ld⟩, id', true, false, 0,
            [], false, [], none⟩
          ihave Hmsg : iprop(|={⊤}=> (v3rpc.pbWatchResponseU (GF := GF)).send «$r0_ptr» m) $$ [Hwr]
          · iapply (v3rpc.pbWatchResponseU_send_ctrl «$r0_ptr»
              (etcdserverpb.WatchResponse.mk _ h _ _ _ _ _ _ slice.nil slice.nil _) hc m rfl rfl rfl Hhc.2 Hhc.1
              rfl rfl rfl rfl rfl rfl rfl)
            iframe Hwr Hh
          imod Hmsg with #Hmsg
          wp_apply_core chan.wp_select_blocking
          iapply BigAndL.bigAndL_cons.2
          isplit
          · -- `sws.ctrlStream <- wr`
            simp only [chan.blockingClausePre]
            iexists (Loc), inferInstance, inferInstance, inferInstance, inferInstance, r.ctrl,
              r.γctrl.chanName, «$r0_ptr»
            isplit
            · ipureintro; exact ⟨rfl, rfl⟩
            isplit
            · iunfold isSpsc at Hspsc; icases Hspsc with ⟨$, -⟩
            iapply spsc_send_au r.γctrl r.ctrl _ _ sent «$r0_ptr» _ $$ Hspsc [$Hlc1 $Hlc2 $Hlc3] [Hprod Hans Hidt Hlog]
            · iframe Hprod
              iunfold v3rpc.ctrlP
              iexists m
              iframe Hmsg
              isplitr
              · ipureintro; exact ⟨rfl, rfl, rfl⟩
              isplitr
              · ipureintro; exact Nat.zero_le _
              iunfold v3rpc.ctrlOk
              iexists L.length, (.create c)
              iframe Hat Hans
              isplitr
              · ipureintro
                exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inr ⟨rfl, hsr0, Hid⟩⟩
              simp only [v3rpc.ctrlWatcher, m, Bool.false_eq_true, ↓reduceIte]
              iexists i
              isplitr
              · ipureintro
                unfold v3rpc.createRangeOk v3rpc.createRgOk
                refine ⟨?_, Hiflt⟩
                rw [Hirg]
                unfold mvcc.watchRangeOf
                refine ⟨rfl, rfl, rfl, ?_⟩
                by_cases h1 : c.rangeEnd = []
                · simp only [h1, ↓reduceIte, Hes2.1 h1]
                · by_cases h2 : c.rangeEnd = [W8 0]
                  · simp [h2, Hes2.2 h1]
                  · simp only [h1, h2, ↓reduceIte, Hes2.2 h1]
              iframe Hreg Hidt Hk Hpki
              isplitl [Hlog]
              · -- the first revision: the start revision, or the certified log's length
                by_cases h0 : c.startRev = W64 0
                · rw [ite_eq_left h0]
                  iexists σ.log
                  iframe Hlog
                  ipureintro
                  rw [Hilo]; unfold mvcc.api.watchLo; rw [ite_eq_left h0]
                · rw [ite_eq_right h0]
                  ipureintro
                  rw [Hilo]; unfold mvcc.api.watchLo; rw [ite_eq_right h0]
              -- the registration's authorization (the auth plan's A4): the passed check's class
              iunfold v3rpc.watchAuthed
              ihave ⟨%info, #Hcl, #Hbd⟩ := Hcls $$ %rfl
              iexists r.srv.E.authMode, info
              iframe Htag
              isplitr
              · iapply apply.watchClassFrom_of_classResFrom $$ Hcl
              iintro !> %hon
              iapply Hbd; ipureintro; exact hon
            iintro !> Hprod
            wp_auto
            recv_next
          iapply BigAndL.bigAndL_cons.2
          isplit
          · -- `<-sws.closec`: return
            simp only [chan.blockingClausePre]
            iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, r.cc, r.γcc
            isplit
            · ipureintro; rfl
            isplit
            · iapply ownBroadcastChan_is_chan $$ Hcc
            iapply broadcast_chan_receive _ _ _ _ _ $$ Hcc
            iintro -
            wp_auto
            recv_ret_nil
          iapply BigAndL.bigAndL_nil.2
          itrivial
        · -- refused (the empty range, or the stream closed)
          ihave ⟨%ei, %mE, %Hwei, #Heim, %HlE⟩ : ∃ (ei : GoInterfaceOk) (mE : GoString),
              ⌜werr = GoInterface.ok ei⌝ ∗ go_etcd_io.etcd.cache.v3.errorMsgIs ei mE ∗
                ⌜mE.length ≤ EtcdPb.cancelReasonMax ∧ models_lab.pbcodec.utf8Valid mE = true⌝ $$ []
          · icombine Hge HeEWRg gives %Heq
            ihave ⟨%mE, #HmE, %HlE⟩ := REW $$ HeEWRg
            iexists eEWR, mE
            isplitr
            · ipureintro; exact Heq
            iframe HmE
            ipureintro; exact HlE
          subst Hwei
          wp_auto
          ws_rev
          wp_apply (hHdr sws r Up Dn _ ci tok cd) $$ [] as %h ⟨%t, %ld, %hc, #Hh, %Hhc⟩
          · iframe #
          (try wp_auto)
          err_msg_is ei Heim
          create_refused mE HlE
      -- not permitted: the denied response
      wp_auto
      wp_join iprop(∃ reason : GoString, cancelReason_ptr ↦ reason ∗ err_ptr ↦ GoInterface.ok pi ∗
          sws_ptr ↦ sws ∗ ⌜reason.length ≤ EtcdPb.cancelReasonMax ∧ models_lab.pbcodec.utf8Valid reason = true⌝) at next with [cancelReason err sws]
          as ⟨%reason, cancelReason, err, sws, %Hlr⟩
      · wp_apply v3rpc.wp_Is_applyErr hIs (GoInterface.ok pi) aInv HaInvL $$ [] as %b1 -
        · iframe #
        wp_if_destruct
        · err_msg_is eInv HmInv'
          wp_auto
          wp_join_done
          all_goals (iexists _; iframe; ipureintro; exact HlInv)
        wp_apply v3rpc.wp_Is_applyErr hIs (GoInterface.ok pi) aOld HaOldL $$ [] as %b2 -
        · iframe #
        wp_if_destruct
        · err_msg_is eOld HmOld'
          wp_auto
          wp_join_done
          all_goals (iexists _; iframe; ipureintro; exact HlOld)
        wp_apply v3rpc.wp_Is_applyErr hIs (GoInterface.ok pi) aEmp HaEmpL $$ [] as %b3 -
        · iframe #
        wp_if_destruct
        · err_msg_is eEmp HmEmp'
          wp_auto
          wp_join_done
          all_goals (iexists _; iframe; ipureintro; exact HlEmp)
        wp_apply v3rpc.wp_Is_applyErr hIs (GoInterface.ok pi) aDen HaDenL $$ [] as %b4 -
        · iframe #
        cases b4
        · wp_auto
          wp_apply hZE as %fld -
          wp_apply wp_slice_literal (l := [fld])
          isplitr
          · ipureintro; rfl
          iintro %fsl -
          wp_auto
          wp_apply hZErr $$ []
          · iframe #
          err_msg_is eDen HmDen'
          wp_auto
          wp_join_done
          all_goals (iexists _; iframe; ipureintro; exact HlDen)
        · wp_auto
          err_msg_is eDen HmDen'
          wp_auto
          wp_join_done
          all_goals (iexists _; iframe; ipureintro; exact HlDen)
      ws_rev
      wp_apply +noauto (hHdr sws r Up Dn _ ci tok cd) $$ [] as %h ⟨%t, %ld, %hc, #Hh, %Hhc⟩
      · iframe #
      create_refused reason Hlr
    · -- cancel
      ihave ⟨Hrt, #Hat⟩ := v3rpc.srvRecvTok_upAtW r.γs L (.cancel cid) $$ Hrt
      icases Hm with ⟨%cr, %Hcrn, Hon, #Hcid⟩
      iunfold v3rpc.oneofCancel at Hon
      icases Hon with ⟨%w, %Hu', #Hw⟩
      subst Hu'
      wp_auto
      rw [decide_eq_false Hcrn]
      wp_auto
      -- `Cancel`'s update (O2), with the client's cancel request
      ihave Hcau := v3rpc.cancel_au (v3rpc.cancelQ r.γs) hP r.ι r.γreg r.γtok r.γpk r.γcl cid $$ [Hinv]
      · iframe Hinv
        iunfold v3rpc.cancelQ
        iexists _
        iexact Hat
      wp_apply (hCancel r.W.γm r.ι cid (fun _ => iprop(True))) $$ [$Hcau] as %cerr -
      · iframe #
      rcases cerr with ce | _
      rotate_left
      · -- `err == nil`: the canceled response (whichever of `Cancel`'s outcomes)
        wp_auto
        ws_rev
        wp_apply +noauto (hHdr sws r Up Dn _ ci tok cd) $$ [] as %h ⟨%t, %ld, %hc, #Hh, %Hhc⟩
        · iframe #
        wp_auto_lc 3
        irename «$r0» => Hwr
        let m : v3rpc.WatchRespM := ⟨⟨r.srv.cid, r.srv.mid, rv, t, ld⟩, cid, false, true, 0,
          [], false, [], none⟩
        ihave Hmsg : iprop(|={⊤}=> (v3rpc.pbWatchResponseU (GF := GF)).send «$r0_ptr» m) $$ [Hwr]
        · iapply (v3rpc.pbWatchResponseU_send_ctrl «$r0_ptr»
            (etcdserverpb.WatchResponse.mk _ h _ _ _ _ _ _ slice.nil slice.nil _) hc m rfl rfl rfl Hhc.2 Hhc.1
            rfl rfl rfl rfl rfl rfl rfl)
          iframe Hwr Hh
        imod Hmsg with #Hmsg
        wp_apply_core chan.wp_select_blocking
        iapply BigAndL.bigAndL_cons.2
        isplit
        · -- `sws.ctrlStream <- wr`
          simp only [chan.blockingClausePre]
          iexists (Loc), inferInstance, inferInstance, inferInstance, inferInstance, r.ctrl,
            r.γctrl.chanName, «$r0_ptr»
          isplit
          · ipureintro; exact ⟨rfl, rfl⟩
          isplit
          · iunfold isSpsc at Hspsc; icases Hspsc with ⟨$, -⟩
          iapply spsc_send_au r.γctrl r.ctrl _ _ sent «$r0_ptr» _ $$ Hspsc [$Hlc1 $Hlc2 $Hlc3] [Hprod Hans]
          · iframe Hprod
            iunfold v3rpc.ctrlP
            iexists m
            iframe Hmsg
            isplitr
            · ipureintro; exact ⟨rfl, rfl, rfl⟩
            isplitr
            · ipureintro; exact Nat.zero_le _
            iunfold v3rpc.ctrlOk
            iexists L.length, (.cancel cid)
            iframe Hat Hans
            isplitr
            · ipureintro
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            simp only [v3rpc.ctrlWatcher]
            itrivial
          iintro !> Hprod
          wp_auto
          wp_apply sync.RWMutex.wp_Lock_guard (swsF sws go!"mu") (v3rpc.swsMu r.pm r.vm r.fm r.γpk) $$ []
            as ⟨Hlk, HP⟩
          · iframe #
          iunfold v3rpc.swsMu at HP
          icases HP with ⟨%PM, %VM, %FM, HPm, HVm, HFm, #Hvm⟩
          wp_apply (wp_mapDelete r.pm PM cid go_etcd_io.etcd.server.v3.storage.mvcc.WatchID.ty go.bool)
            $$ [$HPm] as HPm
          wp_apply (wp_mapDelete r.vm VM cid go_etcd_io.etcd.server.v3.storage.mvcc.WatchID.ty go.bool)
            $$ [$HVm] as HVm
          wp_apply (wp_mapDelete r.fm FM cid go_etcd_io.etcd.server.v3.storage.mvcc.WatchID.ty go.bool)
            $$ [$HFm] as HFm
          wp_apply sync.RWMutex.wp_Unlock_guard (swsF sws go!"mu") (v3rpc.swsMu r.pm r.vm r.fm r.γpk)
            $$ [$Hlk HPm HVm HFm]
          · iframe #
            inext
            iunfold v3rpc.swsMu
            iexists _, _, _
            iframe
            iintro !> %id %b %hb
            by_cases h : id = cid
            · subst h; rw [GMap.lookup_delete_eq] at hb; cases hb
            · rw [GMap.lookup_delete_ne _ (Ne.symm h)] at hb
              iapply Hvm $$ %id %b %hb
          recv_next
        iapply BigAndL.bigAndL_cons.2
        isplit
        · -- `<-sws.closec`: return
          simp only [chan.blockingClausePre]
          iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, r.cc, r.γcc
          isplit
          · ipureintro; rfl
          isplit
          · iapply ownBroadcastChan_is_chan $$ Hcc
          iapply broadcast_chan_receive _ _ _ _ _ $$ Hcc
          iintro -
          wp_auto
          recv_ret_nil
        iapply BigAndL.bigAndL_nil.2
        itrivial
      · -- an error: nothing
        wp_auto
        recv_next
    · -- progress
      ihave ⟨Hrt, #Hat⟩ := v3rpc.srvRecvTok_upAtW r.γs L .progress $$ Hrt
      icases Hm with ⟨%cr, %Hcrn, Hon⟩
      iunfold v3rpc.oneofProgress at Hon
      icases Hon with ⟨%w, %Hu', #Hw⟩
      subst Hu'
      wp_auto
      rw [decide_eq_false Hcrn]
      wp_auto
      wp_apply sync.RWMutex.wp_Lock_guard (swsF sws go!"mu") (v3rpc.swsMu r.pm r.vm r.fm r.γpk) $$ []
        as ⟨Hlk, HP⟩
      · iframe #
      wp_apply (hRPA r.W.γm r.ι) $$ [$Hrdr] as %b Hrdr
      · iframe #
      wp_apply sync.RWMutex.wp_Unlock_guard (swsF sws go!"mu") (v3rpc.swsMu r.pm r.vm r.fm r.γpk)
        $$ [$Hlk $HP]
      recv_next
    · -- other: excluded (`watchReqOk`)
      ihave ⟨%Hok, -⟩ := Hup $$ HUp
      exact Hok.elim
  · -- io.EOF
    iunfold v3rpc.eofIs at Heofi
    icombine Heofi HeofG gives %Heq
    subst Heq
    wp_apply hIs (· = GoInterface.ok eofE) (fun _ => False) (GoInterface.ok eofE)
      (GoInterface.ok eofE) (fun tii h => by cases h; exact HeofL.1.1)
      (_root_.Perennial.errors.treeTyped_pointer eofE _ HeofL.1.1) $$ [] as %b ⟨-, %HbT, -⟩
    · iframe #
      isplitl
      · iapply _root_.Perennial.errors.errorIsTree_leaf eofE _ _ HeofL.1.2.1 HeofL.1.2.2.1
      · ipureintro; rfl
    wp_if_destruct
    rotate_left
    · recv_ret_nil
    -- `errors.Is(err, io.EOF)` of `io.EOF` itself is `true`
    exact absurd (HbT _ rfl HeofL.1.1 rfl) (by simp)
  · -- another error
    ihave #Hse0 := Hse
    ihave HseX := streamErr_tree _ $$ Hse
    icases HseX with ⟨%Hty, #HseT⟩
    ihave ⟨%S, %M, #Ht, %HS⟩ := HseT $$ %(GoInterface.ok eofE)
    wp_apply hIs S M err (GoInterface.ok eofE) (fun tii h => by cases h; exact HeofL.1.1)
      (HS.2 (fun tii h => by cases h; exact HeofL.1.1)) $$ [] as %b -
    · iframe #; ipureintro; exact HS.1
    wp_if_destruct
    rotate_left
    · recv_ret_nil
    rcases err with ei | _
    · wp_auto
      wp_for_post
      iapply HΦ
      isplitr
      · iright; iframe Hse0 Hso

      iframe Hrdr HRD
      iexists _; iexact Hprod
    · exact absurd rfl Hne

end proof

end EtcdGrove
end Perennial
