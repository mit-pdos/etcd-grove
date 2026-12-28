/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/snapshotHandler__ServeHTTP.lean`
(rafthttp stage 7e, D42). Lean-first. A `POST` to the snapshot path is a snapshot sender's
(`snapReq`) with a streamed body of the contract `snapSReq`: the envelope decoded from the body's
prefix is the sender's message (`msgFrame_prefix_eq`: frames comparable with its frame are its
frame), and the rest is a bbolt image of the certificate's data, which `SaveDBFrom` saves.
-/
module

public import Proof.AbstractBullets
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.snapshotHandler__ServeHTTP
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.snapshotReceives__begin
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.ReceiveBody
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.checkClusterCompatibilityFromHeader
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.messageDecoder__decodeLimit
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter__SaveDBFrom
public import Spec.google_golang_org.protobuf.proto.SizeMessage
public import Spec.fmt.SprintfArgs
public import Spec.errors.AsLeaf
public import Spec.context.TODO
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.TodoCtx
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Uint64
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.Int64
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Spec.github_com.prometheus.client_golang.prometheus.CounterVec__WithLabelValues
public import Spec.github_com.prometheus.client_golang.prometheus.GaugeVec__WithLabelValues
public import Spec.github_com.prometheus.client_golang.prometheus.HistogramVec__WithLabelValues
public import Spec.github_com.dustin.go_humanize.Bytes
public import Spec.go_etcd_io.raft.v3.raftpb.Message__GetFrom
public import Spec.go_etcd_io.raft.v3.raftpb.Message__GetType
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndex
public import Spec.time.Duration__String
public import Perennial.Spec.time.Duration__Seconds
public import Perennial.Spec.time.Now
public import Perennial.Spec.time.Since
public import Proof.github_com.mit_pdos.etcd_grove.FirstCallee
public import Proof.go_etcd_io.raft.v3.MsgRead
public import Perennial.Proof.fmt.Link
public import Proof.fmt.SprintfPure

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -7% of this module's CPU (2026-12-21; notes/STATUS.md, "Build performance (2026-12-21)").
set_option abstractBullets 20

-- Build speed: the unused-variables linter cost 1.2s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.raft.v3

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **Frames of encodings below `2^63` bytes, one a prefix of the other, are of one encoding.** -/
theorem msgFrame_prefix_eq {bs bs' : List w8} (hl : bs.length < 2 ^ 63) (hl' : bs'.length < 2 ^ 63)
    (h : msgFrame bs' <+: msgFrame bs ∨ msgFrame bs <+: msgFrame bs') : bs' = bs := by
  rcases h with ⟨x, hx⟩ | ⟨x, hx⟩
  · unfold msgFrame at hx
    exact (chunk_eq (x := x) (y := []) hl' hl (by rw [List.append_nil]; exact hx)).1
  · unfold msgFrame at hx
    exact (chunk_eq (x := x) (y := []) hl hl' (by rw [List.append_nil]; exact hx)).1.symm

/-- A message's snapshot's metadata, read out of an owned message and put back. -/
theorem msgPtsC_snapMeta (ml : Loc) (dq dqe : DFrac) (cap : Bool) (st : MsgSt) (sn : SnapshotM)
    (h : st.snap = some sn) :
    msgPtsC (GF := GF) ml dq dqe cap st ⊢ ∃ ps pm : Loc,
      ml.[raftpb.Message, go!"Snapshot"] ↦{dq} ps ∗ ps.[raftpb.Snapshot, go!"Metadata"] ↦{dq} pm ∗
      smOpt pm dq sn.Metadata' ∗
      (ml.[raftpb.Message, go!"Snapshot"] ↦{dq} ps -∗ ps.[raftpb.Snapshot, go!"Metadata"] ↦{dq} pm -∗
        smOpt pm dq sn.Metadata' -∗ msgPtsC ml dq dqe cap st) := by
  unfold msgPtsC
  rw [h]
  iintro H
  iNamed H
  have Hml := Hnn
  unfold snapOpt ownSnapM
  iNamed Hsn
  iexists ps, pm
  iframe HSn HM Hm
  iintro HSn HM Hm
  iexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  iframe
  iframe #
  isplitr
  · ipureintro; exact Hml
  iexists _, _, _
  iframe
  iframe #
  ipureintro; exact Hnn

/-- An error `errStrOk` is an argument `fmt` formats by its `Error()` (`fmt.isArg_error`). -/
theorem isArg_of_errStrOk [_root_.Perennial.fmt.Assumptions] (ei : GoInterfaceOk) :
    http.errStrOk (GF := GF) (.ok ei) ⊢ _root_.Perennial.fmt.isArg (.ok ei) (.method fun _ => True) := by
  unfold http.errStrOk
  iintro (%h | ⟨%ei', %h, #HE, -, %hF⟩)
  · cases h
  · cases h
    iapply (fmt.isArg_error _ hF.1 hF.2)
    unfold _root_.Perennial.fmt.stringMethodSpec; iexact HE

/-- An application to a panic is that panic. -/
theorem wp_app_panic (e : Expr) (q : val) (Φ : val → IProp GF) :
    Φ (PanicV q) ⊢ WP (App e (Val (PanicV q))) {{ Φ }} :=
  wp_unwind [EctxItem.AppRCtx e] (by simp [EctxItem.unwinds]) q Φ

/-- A member's protocol of a `POST` to the snapshot path carrying a cluster id: a snapshot request. -/
theorem raftProto_req_snap (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) :
    (raftProto Rh).req R γk ⊢
      ⌜R.meth = go!"POST" ∧ R.path = snapPath ∧ clusterHdrOk R.hdr⌝ → snapReq Rh R γk := by
  show iprop((⌜R.meth = go!"POST" ∧ R.path = go!"/raft" ∧ clusterHdrOk R.hdr⌝ → pipeReq Rh R γk) ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path ∧ clusterHdrOk R.hdr⌝ → streamReq Rh R γk) ∗
    (⌜R.meth = go!"POST" ∧ R.path = snapPath ∧ clusterHdrOk R.hdr⌝ → snapReq Rh R γk) ∗
    ⌜raftLeaseReqOk R⌝ ∗ ⌜raftNoPromote R⌝) ⊢ _
  iintro ⟨-, -, Hs, -, -⟩
  iexact Hs

end lemmas

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions]

set_option hygiene false in
/-- `http.Error(w, msg, code)` or `w.WriteHeader(code)` of a status other than `403`, `200` and
`410`, the headers set (`Hhd`, `Hver`): the writer committed (`Hw`). -/
local macro "resp_ok" : tactic => `(tactic| (
  simp only [raftHttpNet]
  isplitr
  · imodintro; iapply raftProto_resp_of <;> first | decide | exact Hnm
  isplitr
  · ipureintro; decide
  simp only [http.hdrsReady]
  iexists _; iframe; ipureintro; exact ⟨Hver, Hrok⟩))

set_option hygiene false in
/-- `vec.WithLabelValues(x)` of a metric vector of label `From` (`HWLV`, with the vector `v` and
its label fact `Hl`), `x` ASCII by `hx`: the `[]string{x}` literal, the call; the metric's spec as
`Hmet`. -/
local macro "with_from" Hf:term:max x:term:max hx:term:max :
    tactic => `(tactic| (
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoString) [$x]
  isplitr
  · ipureintro; rfl
  iintro %lsl ⟨Hlsl, -⟩
  (try wp_auto)
  wp_apply ($Hf _ [$x] _) $$ [Hlsl] as %met ⟨%meti, %Hmeti, #Hmet, -⟩
  · iframe; iframe #
    ipureintro
    refine ⟨by simp, fun v hv => ?_⟩
    simp only [List.mem_singleton] at hv
    subst hv; exact utf8Valid_of_ascii _ $hx
  subst Hmeti))

set_option hygiene false in
/-- A counter's `Inc()` (`Hmet`, `counterSpec`). -/
local macro "cnt_inc" : tactic => `(tactic| (
  iunfold prometheus.counterSpec at Hmet
  icases Hmet with ⟨#HInc, -⟩
  wp_apply HInc))

set_option hygiene false in
/-- A log call's fields and the call. -/
local macro "zap_log" : tactic => `(tactic| (
  repeat' (first_callee
    | "GetIndex" => (wp_apply hGetIndex pm (DFrac.own 1) sn.Metadata' $$ [Hsm] as Hsm; iframe; iframe #)
    | "String" => (wp_apply hIDStringPtr as %_ -)
    | "zap.Uint64" => (wp_apply hZUint64 as %_ -)
    | (wp_apply hZInt as %_ -)
    | "zap.Int64" => (wp_apply hZInt64 as %_ -)
    | "zap.String" => (wp_apply hZString as %_ -)
    | "zap.Error" => (wp_apply hZError as %_ -)
    | "go_humanize.Bytes" => (wp_apply hBytes as %_ -)
    | (wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field); isplitr; (ipureintro; rfl);
       iintro %_ ⟨-, -⟩)
    | "Info" => (wp_apply hInfo hv.lg' _ _ $$ []; (iframe #))
    | "Warn" => (wp_apply hWarn hv.lg' _ _ $$ []; (iframe #))
    | wp_auto)))

set_option hygiene false in
/-- `fmt.Sprintf(format, err)` of an error whose `Error()` returns (`He`, `errStrOk`). -/
local macro "sprintf_err" f:str pre:str e:term:max : tactic => `(tactic| (
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoInterface) [$e]
  isplitr
  · ipureintro; rfl
  iintro %asl ⟨Hasl, -⟩
  (try wp_auto)
  wp_apply hSprintf (go!$f) [.lit go!$pre, .dir none _root_.Perennial.fmt.verb_v, .lit go!")"] _ _ [.method fun _ => True] (DFrac.own 1) (by fmt_encode) (by fmt_fits)
    $$ [Hasl] as %msg -
  · iframe
    iapply BigSepL2.bigSepL2_cons.2
    isplitl
    · iapply isArg_of_errStrOk $$ He
    · iapply BigSepL2.bigSepL2_nil.2; itrivial))

set_option hygiene false in
/-- The deferred `snapshotReceiveInflights.WithLabelValues(from).Dec()`. -/
local macro "run_dec" : tactic => `(tactic| (
  (try wp_auto)
  with_from (HRIl.1) fs (Hfs ▸ types.idStr_ascii _)
  iunfold go_etcd_io.etcd.server.v3.storage.mvcc.gaugeSpec at Hmet
  icases Hmet with ⟨-, #HDec, -⟩
  wp_apply HDec
  (try wp_auto)))

set_option hygiene false in
/-- The deferred `end()` (`Hend`, `recvEndOk`): the receive's share given back, its ticket returned. -/
local macro "run_end" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply Hend $$ Hsh as Htick
  (try wp_auto)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem rafthttp.snapshotHandler.ServeHTTP.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hRespHeader : http.RespHeader_spec (GF := GF))
    (hHeaderSet : http.HeaderSet_spec (GF := GF))
    (hError : ∀ H : http.HttpNet GF, http.Error_spec H)
    (hWriteHeader : ∀ H : http.HttpNet GF, http.respWriteHeader_spec H)
    (hBegin : rafthttp.snapshotReceives.begin.spec (GF := GF) (hG := hG))
    (hRBRead : rafthttp.receiveBody.Read.spec (GF := GF) (hG := hG))
    (hCheck : rafthttp.checkClusterCompatibilityFromHeader.spec (GF := GF) (hG := hG))
    (hDecode : rafthttp.messageDecoder.decodeLimit.spec (GF := GF) (hG := hG))
    (hSave : snap.Snapshotter.SaveDBFrom.spec (GF := GF) (hG := hG))
    (hSize : proto.SizeMessage.spec (GF := GF) (hG := hG))
    (hSprintf : fmt.SprintfArgs.spec (GF := GF) (hG := hG))
    (hAs : errors.AsLeaf.spec (GF := GF) (hG := hG))
    (hTODO : context.TODO.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hZString : zap.String.spec (GF := GF) (hG := hG))
    (hZError : zap.Error.spec (GF := GF) (hG := hG))
    (hZUint64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hZInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hZInt64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hIDString : types.ID.String.spec (GF := GF) (hG := hG))
    (hIDStringPtr : types.ID.String.spec (GF := GF) (hG := hG))
    (hCWLV : prometheus.CounterVec.WithLabelValues.spec (GF := GF) (hG := hG))
    (hGWLV : prometheus.GaugeVec.WithLabelValues.spec (GF := GF) (hG := hG))
    (hHWLV : prometheus.HistogramVec.WithLabelValues.spec (GF := GF) (hG := hG))
    (hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hGetFrom : raftpb.Message.GetFrom.spec (GF := GF) (hG := hG))
    (hGetType : raftpb.Message.GetType.spec (GF := GF) (hG := hG))
    (hGetIndex : raftpb.SnapshotMetadata.GetIndex.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.spec (GF := GF) (hG := hG))
    (wp_Since : time.Since.spec (GF := GF) (hG := hG))
    (hDurString : _root_.Perennial.time.Duration.String.spec (GF := GF) (hG := hG))
    (hSeconds : time.Duration.Seconds.spec (GF := GF) (hG := hG))
    (hAsT : errors.AsTarget rafthttp.writerToResponse.ty) :
    rafthttp.snapshotHandler.ServeHTTP.spec (GF := GF) (hG := hG) := by
  intro Rh a γd Rs γv γf q0 h wi r R γk rd Hhost Hpath
  have Hnm : R.path ≠ membersPath ∧ R.path ≠ raftHkvPath ∧ R.path ≠ raftVersionPath ∧ R.path ≠ leaseInternalPath :=
    ⟨by rw [Hpath]; exact snapPath_ne_members, by rw [Hpath]; unfold snapPath raftHkvPath; decide,
      by rw [Hpath]; exact snapPath_ne_version,
      by rw [Hpath]; unfold snapPath leaseInternalPath; decide⟩
  iintro #Hpkg #Hh #HR #Hreq Htk Hbody Hw Hhd HRs Htick
  iunfold snapHandlerOk at Hh
  icases Hh with ⟨%hv, %sd, %Rm, #Hhv, #Hhvlg, %Hhvok, #Hraft, #Hss, #Hdir, #Hrcv, #Haddr⟩
  rw [method_unfold (t := go.GoType.PointerType rafthttp.snapshotHandler.ty) (m := go!"ServeHTTP")]
  wp_auto
  ihave #HR0 := HR
  iunfold http.reqAt at HR
  icases HR with ⟨#HMeth, ⟨%u, #HU, #HUP, -⟩, ⟨%hm, %hs, #HHm, #Hhs, %Hview⟩, ⟨%ra, #HRA, %Hra⟩, #HB, %Hrdnn, -⟩
  iStructNamed Hhv
  ihave Hri : (go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.rafthttpInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hri with ⟨-, -, -, -, -, -, #HIV, #HCM, #HES, -, ⟨%vRB, #HRB, %HRBl⟩,
    ⟨%vRF, #HRF, %HRFl⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%vR, #HRc, %HRl⟩,
    ⟨%vRI, #HRI, %HRIl⟩, ⟨%vRFl, #HRFl, %HRFll⟩, ⟨%vRS, #HRS, %HRSl⟩, -, -⟩
  wp_bind (App (Val wrapDefer) _)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  imod machineClockLb_min with #Hmclk
  wp_apply (wp_Now _) $$ [$Hmclk] as %t0 -
  (try wp_auto)
  wp_if_destruct
  · -- a `POST`: `w.Header().Set("X-Etcd-Cluster-ID", h.cid.String())`
    (try wp_auto)
    wp_apply hIDStringPtr as %cs %Hcs
    wp_apply hRespHeader _ wi [] rfl $$ [$Hhd] as %hm' ⟨Hhm', Hhcl⟩
    wp_apply hHeaderSet hm' [] $$ [$Hhm'] as Hhm'
    ihave Hhd := Hhcl $$ Hhm'
    have Hver : verHdrOk (http.hdrSet [] go!"X-Etcd-Cluster-ID" cs) :=
      verHdrOk_set _ _ _ (by decide) verHdrOk_nil
    have Hrok : http.respHdrsOk (http.hdrSet [] go!"X-Etcd-Cluster-ID" cs) :=
      respHdrsOk_set_raft _ _ _ (Or.inl rfl) http.respHdrsOk_nil (Hcs ▸ idStr_hdrValOk _)
    -- the header check
    wp_apply hCheck hv.lg' hv.localID' hv.cid' hm hs $$ [$Hhs $Hhvlg] as %rv Hrv
    icases Hrv with (%Hrv | ⟨%e, %Hre, #He⟩)
    · rcases Hrv with ⟨rfl, Hcid⟩ | ⟨p, rfl⟩
      · -- `nil`: `addRemoteFromRequest(h.tr, r)`
        wp_auto
        -- `end, ok := h.receives.begin()`
        wp_apply hBegin hv.receives' γv γf (snapDirShr γd) q0 $$ [$Htick] as %fend %bok Hb
        · iframe #
        cases bok with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          irename Hb => Htick
          (try wp_auto)
          wp_apply hError (raftHttpNet Rh) _ a R γk $$ [$Hw Hhd] as Hw
          · resp_ok
          with_from HRFll go!"UNKNOWN_SNAPSHOT_SENDER" (by unfold asciiStr; decide)
          cnt_inc
          (try wp_auto)
          iframe HRs Htick; unfold http.handlerDone; ileft; iexists _, _; iexact Hw
        | true =>
        simp only [↓reduceIte]
        icases Hb with ⟨%qsh, Hsh, Hend⟩
        iunfold recvEndOk at Hend
        (try wp_auto)
        ihave #Hsr0 : snapReq Rh R γk $$ []
        · iapply raftProto_req_snap $$ Hreq
          ipureintro; exact ⟨Hif, Hpath, clusterHdrOk_of_check Hview Hcid⟩
        iunfold snapReq at Hsr0
        icases Hsr0 with %Hfrom
        ihave Htk := http.reqTicketOnce_use R γk (http.onceOnly_post R Hif Hfrom.2) $$ Htk
        wp_apply Haddr $$ [$HR0]
        · ipureintro; rw [← Hhvok, ← Hhost]; exact Hfrom.1
        -- the body: a stream of the protocol's contract
        iunfold http.reqBody at Hbody
        icases Hbody with (⟨%Hns, -⟩ | ⟨-, %Pre, %Φ, #Hsreq, %Hpc, Hbs⟩)
        · exfalso; exact Hns ⟨Hif, Hpath, clusterHdrOk_of_check Hview Hcid⟩
        rw [show ((raftHttpNet Rh).proto a).sreq R γk Pre Φ = snapSReq Rh R γk Pre Φ from rfl]
        iunfold snapSReq at Hsreq
        icases Hsreq with ⟨%st0, %bs0, %sn, %D, %Tb, %Hs0, #HTb, #HP, #Hdep, #Himg⟩
        obtain ⟨Hw0, Hwe0, Hbl0, Hto0, Hty0, Hsn0, Hrs0, HPre, HPhi⟩ := Hs0
        -- `body := &receiveBody{r: r.Body, s: h.receives}`
        -- `dec := &messageDecoder{r: body}`; `dec.decodeLimit(snapshotLimitByte)`
        iStructNamedSuffix «$r0» "_d"
        ipersist r_d
        iclear __d
        iStructNamedSuffix «$r0» "_b"
        ipersist r_b
        ipersist s_b
        ihave ⟨%bl, body, #Hbr, #Hbs', #Hdr⟩ : ∃ bl : Loc, body_ptr ↦ bl ∗ bl.[rafthttp.receiveBody, go!"r"] ↦□ rd ∗
            bl.[rafthttp.receiveBody, go!"s"] ↦□ hv.receives' ∗
            «$r0_ptr».[rafthttp.messageDecoder, go!"r"] ↦□ recvBodyIface bl $$ [body]
        · iexists _; iframe body #
        (try wp_auto)
        ihave #Hrf := recvBody_readFullAt hRBRead bl hv.receives' γv γf (snapDirShr γd) q0 rd Pre Φ $$ Hpkg Hbr Hbs' Hrcv
        wp_apply hDecode _ (recvBodyIface bl) (http.bodyStream rd Pre Φ) (fun rs => iprop(⌜Pre rs⌝)) []
            (W64 67108864) (by decide) $$ [$Hbs] as %ml %err ⟨#Herr, %Hml, %rs', Hbs, Hok⟩
        · iframe #
          iintro !> %bs %Hb
          ipureintro
          intro hl
          have := msgFrame_prefix_eq Hbl0 hl (HPre _ Hb)
          subst this
          exact ⟨st0, Hw0, Hwe0⟩
        ihave #Hzp : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
        · iPkgInit
        ihave #Hrpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
        · iPkgInit
        haveI : go.NotInterface go.uint64 := ⟨by unfold go.uint64; trivial⟩
        cases err with
        | ok ei =>
          -- the envelope does not decode: `400`
          have Hmn : ml = null := by rcases Hml with h | h <;> first | exact h | cases h
          subst Hmn
          (try wp_auto)
          wp_apply hGetFrom.2
          wp_apply hIDString _ as %fs %Hfs
          ihave #He := Herr
          sprintf_err "failed to decode raft message (%v)" "failed to decode raft message (" (GoInterface.ok ei)
          zap_log
          wp_apply hError (raftHttpNet Rh) _ a R γk $$ [$Hw Hhd] as Hw
          · resp_ok
          with_from HRFl ra Hra
          cnt_inc
          with_from HRFll fs (Hfs ▸ types.idStr_ascii _)
          cnt_inc
          run_end
          iframe HRs Htick; unfold http.handlerDone; ileft; iexists _, _; iexact Hw
        | nil =>
          ihave ⟨%bs, %c, %Hb, #HB, Hm⟩ := Hok $$ %rfl
          ihave %HBp := HB
          obtain ⟨Hrs', Hbl, Hwire, -, Hcs, -, Hmsz0, -⟩ := Hb
          -- (rafthttpfix) the content's size, for `proto.Size`: at most twice the 64 MiB read
          have Hcr : c.resps = [] := MsgC.resps_nil_of_model Hwire.1
          have Hcsz : msgSize c < 2 ^ 63 := by
            have h : uint.Z (W64 67108864) = 67108864 := by rfl
            omega
          -- read through half of it until `proto.Size`, which takes the content
          icases msgPtsCC_read ml true c Hcs $$ Hm with ⟨Hm, Hback⟩
          generalize hst : c.model = st at Hwire ⊢
          simp only [List.nil_append] at Hrs'
          subst Hrs'
          have hbs : bs = bs0 := msgFrame_prefix_eq Hbl0 (by word) (HPre _ HBp)
          subst hbs
          have Hweq : wireEq st0 st := pbMessage_wire_eq Hw0 Hwire
          (try wp_auto)
          wp_apply hGetFrom.1 ml _ _ _ st $$ [$Hm] as Hm
          wp_apply hIDString st.msg.From' as %fs %Hfs
          (try wp_auto)
          -- `receivedBytes.WithLabelValues(from).Add(float64(proto.Size(m)))`
          ihave Hm := Hback $$ Hm
          wp_apply hSize.2 ml _ _ _ c Hcr $$ [$Hm] as %msz ⟨Hm, %Hmsz0⟩
          have Hmsz : 0 ≤ sint.Z msz := by rw [Hmsz0 Hcsz]; omega
          -- a `MsgSnap`: its content is not needed further (no size fact for it)
          ihave Hm := msgPtsCC_msgPtsC _ _ _ _ _ Hcs $$ Hm
          rw [hst]
          with_from HRBl fs (Hfs ▸ types.idStr_ascii _)
          iunfold prometheus.counterSpec at Hmet
          icases Hmet with ⟨-, #HAdd⟩
          ihave #HA := HAdd $$ %msz %Hmsz
          wp_apply HA
          -- the type: the sender's `MsgSnap`
          (try wp_auto)
          wp_apply hGetType.1 ml _ _ _ st $$ [$Hm] as Hm
          rw [Hweq.1, Hty0]
          -- `snapshotReceiveInflights.WithLabelValues(from).Inc()`, its `Dec()` deferred
          with_from (HRIl.1) fs (Hfs ▸ types.idStr_ascii _)
          iunfold go_etcd_io.etcd.server.v3.storage.mvcc.gaugeSpec at Hmet
          icases Hmet with ⟨#HInc, -, -⟩
          wp_apply HInc
          (try wp_auto)
          -- the log, reading the snapshot's index
          have Hsn' : st.snap = some sn := by rw [Hweq.2.2.1]; exact Hsn0
          ihave ⟨%psn, %pm, Hmsn, Hmmd, Hsm, Hclose⟩ := msgPtsC_snapMeta ml _ _ _ st sn Hsn' $$ Hm
          zap_log
          -- `n, err := h.snapshotter.SaveDBFrom(r.Body, index)`: the rest of the body, an image of `D`
          ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
          · iPkgInit
          ihave #Heof0 := io.eof_of_init $$ Hio
          iunfold errors.newVar at Heof0
          icases Heof0 with ⟨%xe, #Heof, -⟩
          ihave #Hsro := recvBody_streamReaderOk hRBRead bl hv.receives' γv γf (snapDirShr γd) q0 rd Pre Φ
            (interface.mkOk (go.GoType.PointerType errors.errorString.ty) #xe) $$ Hpkg Hbr Hbs' Hrcv
          -- (#88 F1) `io.Copy` only `Read`s the receive's body, which has no other method
          have Hnw := recvBody_copyReadsOnly (GF := GF) bl
          -- the receive's share of the snapshot directory, lent to the call at the directory's pin
          iapply wp_ncfupd _ _ (by rfl)
          iintro Hnc
          imod snapDirShr_open sd γd Rh.γn.N.img Rm qsh ⊤ (fun _ _ => CoPset.mem_full) $$ Hdir Hsh Hnc
            with ⟨Hnc, %γh, #HdirG, Hsh⟩
          imodintro
          iframe Hnc
          wp_apply hSave hv.snapshotter' sd (recvBodyIface bl) (http.bodyStream rd Pre Φ) Pre Φ _ (msgFrame bs)
              sn.Metadata'.Index' D γd γh qsh Rh.γn.N.img Rm Tb
              (fun t ht => by
                obtain ⟨t', he, hi⟩ := HPhi _ ht
                rw [List.append_cancel_left he]; exact hi) $$ [$Hbs $Hsh]
            as %n %serr ⟨#He, Hsh, %t, Hbs, Hsok⟩
          · iframe #
            isplitl
            · unfold http.ioEOF; iexact Heof
            · ipureintro; exact Hnw
          ihave Hsh := snapDirShr_intro sd γd γh Rh.γn.N.img Rm qsh $$ [$HdirG $Hsh]
          cases serr with
          | ok ei =>
            -- not saved: `500`
            sprintf_err "failed to save KV snapshot (%v)" "failed to save KV snapshot (" (GoInterface.ok ei)
            zap_log
            wp_apply hError (raftHttpNet Rh) _ a R γk $$ [$Hw Hhd] as Hw
            · resp_ok
            with_from HRFll fs (Hfs ▸ types.idStr_ascii _)
            cnt_inc
            run_dec
            run_end
            iframe HRs Htick; unfold http.handlerDone; ileft; iexists _, _; iexact Hw
          | nil =>
            ihave ⟨%Hsv, #Hsaved⟩ := Hsok $$ %rfl
            (try wp_auto)
            -- `receivedBytes.WithLabelValues(from).Add(float64(n))`
            with_from HRBl fs (Hfs ▸ types.idStr_ascii _)
            iunfold prometheus.counterSpec at Hmet
            icases Hmet with ⟨-, #HAdd'⟩
            ihave #HA' := HAdd' $$ %n %Hsv.2
            wp_apply HA'
            (try wp_auto)
            imod machineClockLb_min with #Hmclk
            wp_apply (lc := 1) (wp_Since _) $$ [$Hmclk] as %dd -
            zap_log
            (try wp_auto)
            wp_apply hDurString
            zap_log
            -- `h.r.Process(context.TODO(), m)`: the decoded message, with its bundle
            ihave Hm := Hclose $$ Hmsn Hmmd Hsm
            wp_apply hTODO
            iunfold netRaftOk at Hraft
            icases Hraft with ⟨%ri, %Hri, #HProc, -⟩
            rw [Hri]
            wp_auto
            -- the one-shot part, withdrawn with the request's ticket
            iapply wp_fupd
            imod pipe_withdraw Rh.γn.N γk st0 ⊤ (by simp) $$ Hdep Htk Hlc1 with HO
            ihave #Hctx : nodeCtx (GF := GF) todoCtxVal bgCd $$ []
            · iunfold nodeCtx
              ileft
              iunfold doneNilCtx
              imodintro
              iapply wp_todoCtx_Done'
            wp_apply HProc $$ %todoCtxVal %bgCd %ml [$HRs HO Hm] as %perr ⟨#Hperr, HRs⟩
            · iframe #
              icases msgPtsC_msgPtsCC _ _ _ _ _ $$ Hm with ⟨%c2, Hm, %Hc2⟩
              iunfold netRecv
              iexists st0, c2
              iframe Hm HO HP
              isplitr
              · ipureintro
                refine ⟨?_, Hc2.2, ?_, fun _ hne => absurd Hty0 hne⟩
                · rw [Hc2.1]
                  exact MsgSt.eq_of_wire (by simp [wireOf, Hweq.1, Hweq.2.1, Hweq.2.2.1, Hweq.2.2.2])
                    Hwire.1
                · rw [Hto0, Hhost]; exact Hhvok
              iunfold netSnapRecv
              iintro -
              iexists sn
              iframe #
              ipureintro; exact Hsn0
            iunfold nodeErr at Hperr
            icases Hperr with (%Hpn | #Hps | #Hpc)
            · -- `nil`: `204`
              subst Hpn
              wp_auto
              wp_apply hWriteHeader (raftHttpNet Rh) _ wi a R γk (W64 204) rfl $$ [$Hw Hhd] as Hw
              · resp_ok
              with_from HRl fs (Hfs ▸ types.idStr_ascii _)
              cnt_inc
              (try wp_auto)
              imod machineClockLb_min with #Hmclk
              wp_apply (wp_Since _) $$ [$Hmclk] as %dd' -
              (try wp_auto)
              wp_apply hSeconds as %fsec -
              with_from HRSl fs (Hfs ▸ types.idStr_ascii _)
              iunfold prometheus.observerSpec at Hmet
              wp_apply Hmet
              run_dec
              run_end
              imodintro
              wp_pures
              iframe HRs Htick; unfold http.handlerDone; ileft; iexists _, _; iexact Hw
            · -- `ErrStopped`: not a `writerToResponse`; `500`
              ihave #Hpraft : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
              · iPkgInit
              ihave #Hrinit := go_etcd_io.raft.v3.isInitialized_access $$ Hpraft
              unfold go_etcd_io.raft.v3.isInitialized
              icases Hrinit with ⟨%e1, %e2, %e3, %e4, %e5, %_, %_, %_, %_, %_, #Hrinit⟩
              iNamed Hrinit
              iunfold errStopped at Hps
              icases Hps with ⟨#Hps, %Hpsn⟩
              iunfold EtcdGrove.errorsNewVar at ErrStoppedNew
              icases ErrStoppedNew with ⟨%xs, #Hxs, #HxsM⟩
              icombine Hps Hxs gives %Heq
              subst Heq
              ihave #He := errorString_errStrOk xs _ $$ HxsM
              simp only [interface.mkOk] at *
              wp_auto
              wp_apply hAs xs writerErr_ptr (zero_val _) hAsT (ErrorStringLeaf.leaf _)
                ErrorStringNotWriter.notIn
                (_root_.Perennial.errors.asTargetKind_interface (T := rafthttp.writerToResponse.ty)
                  (by rw [go.is_underlying (t := rafthttp.writerToResponse.ty)]; simp [rafthttp.writerToResponse.underlying, go.isInterfaceType])
                  (by unfold rafthttp.writerToResponse.ty; decide)).1
                (_root_.Perennial.errors.asTargetKind_interface (T := rafthttp.writerToResponse.ty)
                  (by rw [go.is_underlying (t := rafthttp.writerToResponse.ty)]; simp [rafthttp.writerToResponse.underlying, go.isInterfaceType])
                  (by unfold rafthttp.writerToResponse.ty; decide)).2.1
                (_root_.Perennial.errors.asTargetKind_interface (T := rafthttp.writerToResponse.ty)
                  (by rw [go.is_underlying (t := rafthttp.writerToResponse.ty)]; simp [rafthttp.writerToResponse.underlying, go.isInterfaceType])
                  (by unfold rafthttp.writerToResponse.ty; decide)).2.2
                (fun h => by
                  exfalso; rw [go.is_underlying (t := rafthttp.writerToResponse.ty)] at h
                  simp [rafthttp.writerToResponse.underlying, go.isInterfaceType] at h) $$ [$writerErr]
                as writerErr
              sprintf_err "failed to process raft message (%v)" "failed to process raft message ("
                (GoInterface.ok ⟨go.GoType.PointerType errors.errorString.ty, #xs⟩)
              zap_log
              wp_apply hError (raftHttpNet Rh) _ a R γk $$ [$Hw Hhd] as Hw
              · resp_ok
              with_from HRFll fs (Hfs ▸ types.idStr_ascii _)
              cnt_inc
              run_dec
              run_end
              imodintro
              wp_pures
              iframe HRs Htick; unfold http.handlerDone; ileft; iexists _, _; iexact Hw
            · -- a context error: none, `TODO()`'s context is never done
              iunfold ctxErr at Hpc
              icases Hpc with ⟨-, #Hf, -, -⟩
              simp only [bgCd]
              iexfalso
              iexact Hf
      · -- a panic, before any write: the writer given back uncommitted
        cases hp : p.isPanic
        · wp_auto
          iframe HRs Htick; unfold http.handlerDone; iright
          isplitr
          · ipureintro; rfl
          iexact Hw
        · obtain ⟨q, rfl⟩ : ∃ q, p = PanicV q := by cases p <;> simp_all
          wp_auto
          iframe HRs Htick; unfold http.handlerDone; iright
          isplitr
          · ipureintro; rfl
          iexact Hw
    · -- one of the check's two errors: `412`, its message
      subst Hre
      icases He with (#He | #He)
      · iunfold EtcdGrove.errorsNewVar at HIV
        icases HIV with ⟨%x, #Hx, #HErr⟩
        icombine He Hx gives %Heq
        subst Heq
        wp_auto
        wp_apply HErr
        wp_apply hError (raftHttpNet Rh) _ a R γk $$ [$Hw Hhd] as Hw
        · resp_ok
        with_from HRFll go!"UNKNOWN_SNAPSHOT_SENDER" (by unfold asciiStr; decide)
        cnt_inc
        iframe HRs Htick; unfold http.handlerDone; ileft; iexists _, _; iexact Hw
      · iunfold EtcdGrove.errorsNewVar at HCM
        icases HCM with ⟨%x, #Hx, #HErr⟩
        icombine He Hx gives %Heq
        subst Heq
        wp_auto
        wp_apply HErr
        wp_apply hError (raftHttpNet Rh) _ a R γk $$ [$Hw Hhd] as Hw
        · resp_ok
        with_from HRFll go!"UNKNOWN_SNAPSHOT_SENDER" (by unfold asciiStr; decide)
        cnt_inc
        iframe HRs Htick; unfold http.handlerDone; ileft; iexists _, _; iexact Hw
  -- not a `POST`: `w.Header().Set("Allow", "POST")`, `405`
  wp_apply hRespHeader _ wi [] rfl $$ [$Hhd] as %hm' ⟨Hhm', Hhcl⟩
  wp_apply hHeaderSet hm' [] $$ [$Hhm'] as Hhm'
  ihave Hhd := Hhcl $$ Hhm'
  have Hver : verHdrOk (http.hdrSet [] go!"Allow" go!"POST") :=
    verHdrOk_set _ _ _ (by decide) verHdrOk_nil
  have Hrok : http.respHdrsOk (http.hdrSet [] go!"Allow" go!"POST") :=
    respHdrsOk_set_raft _ _ _ (Or.inr (Or.inl rfl)) http.respHdrsOk_nil (by decide)
  wp_apply hError (raftHttpNet Rh) _ a R γk $$ [$Hw Hhd] as Hw
  · resp_ok
  with_from HRFll go!"UNKNOWN_SNAPSHOT_SENDER" (by unfold asciiStr; decide)
  cnt_inc
  iframe HRs Htick; unfold http.handlerDone; ileft; iexists _, _; iexact Hw

end proof

end EtcdGrove
end Perennial
