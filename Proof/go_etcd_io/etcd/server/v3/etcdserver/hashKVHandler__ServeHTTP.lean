/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/hashKVHandler__ServeHTTP.lean` (#85 hashkv3,
2026-12-05; #99, helper "http", 2026-12-19: over `hkvProtoOkC` and `hkvAnsSrc`, the `200`'s body the JSON of the
answer `HashByRev` samples, `hkvBodyOk_of_sample`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.hashKVHandler__ServeHTTP
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__KV
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Cluster
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__ID
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Spec.encoding.json.UnmarshalHashKVRequestPtr
public import Spec.encoding.json.MarshalHashKVResponsePtrBytes
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Int64
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashErrMsg
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashStorageAny
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVJsonRT
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Pipe

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option maxHeartbeats 8000000 in
theorem hashKVHandler.ServeHTTP.wp_proof
    (hRespHeader : http.RespHeader_spec (GF := GF))
    (hHeaderSet : http.HeaderSet_spec (GF := GF))
    (hHeaderGetPtr : http.HeaderGetPtr_spec (GF := GF))
    (hError : ∀ H : http.HttpNet GF, http.Error_spec H)
    (hWrite : ∀ H : http.HttpNet GF, http.respWrite_spec H)
    (hBodyRead : http.bodyRead_spec (GF := GF))
    (hReadAll : http.ReadAll_spec (GF := GF))
    (hClose : http.ReqBodyClose_spec (GF := GF))
    (hID : membership.RaftCluster.ID.spec (GF := GF) (hG := hG))
    (hIDString : types.ID.String.spec (GF := GF) (hG := hG))
    (hCluster : EtcdServer.Cluster.spec (GF := GF) (hG := hG))
    (hKV : EtcdServer.KV.spec (GF := GF) (hG := hG))
    (hUnm : encoding.json.UnmarshalHashKVRequestPtr.spec (GF := GF) (hG := hG))
    (hMarB : encoding.json.MarshalHashKVResponsePtr.specBytes (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hZError : zap.Error.spec (GF := GF) (hG := hG))
    (hZInt64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hsh : mvcc.api.shapes.law (GF := GF))
    (hHSs : ∀ [ThreadBoundLe GF (2 ^ 30)], mvcc.api.store.HashStorage.answer (GF := GF) (hG := hG))
    (hHSw : ∀ [ThreadBoundLe GF (2 ^ 30)], mvcc.api.watchableStore.HashStorage.answer (GF := GF) (hG := hG)) :
    hashKVHandler.ServeHTTP.spec (GF := GF) (hG := hG) := by
  intro _ H a s γ h wi r R γk rd Hk Hproto Hpath
  iintro #Hpkg #Hh #Hsrc #HR Hbody Hw Hhd Htk0 Hrt
  iunfold hkvAnsSrc at Hsrc
  have Hadm : ∀ (st : w64) (w : List w8), st ∈ [W64 405, W64 400, W64 412] →
      ⊢ iprop(⌜w.length < 2 ^ 60⌝ -∗ (H.proto a).resp R γk st w) := by
    intro st w hst
    iintro %hl
    iapply (Hproto.1 R γk st w Hpath hst hl)
  iunfold hkvHandlerOk at Hh
  icases Hh with ⟨%hv, #Hhv, %Hhs, #Hlgz, #Hsrv⟩
  iunfold hkvSrvOk at Hsrv
  icases Hsrv with ⟨%cl, %cid, %kv, #Hclf, #Hcid, #Hkvf, #Hkv⟩
  ihave %Hshp := hsh.1 kv γ $$ Hkv
  obtain ⟨kty, kvv, Hkveq, -⟩ := Hshp
  ihave %Hans := mvcc.api.KV.HashStorage.answer_of_isMvcc hHSs hHSw kv γ $$ Hkv
  have hA := Hans kty kvv Hkveq
  ihave #Pmem : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Ptypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Phttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
  · iPkgInit
  ihave #Pjson : isPkgInit (PROP := IProp GF) pkg_id.encoding.json $$ []
  · iPkgInit
  ihave #Pstrings : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Pmv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
  · iPkgInit
  ihave #Praft : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp $$ []
  · iPkgInit
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #Heof0 := io.eof_of_init $$ Hio
  iunfold errors.newVar at Heof0
  icases Heof0 with ⟨%xe, #Heof, -⟩
  rw [method_unfold (t := go.GoType.PointerType hashKVHandler.ty) (m := go!"ServeHTTP")]
  wp_pures
  iunfold http.reqAt at HR
  icases HR with ⟨#HMeth, ⟨%u, #HU, #HUP, -⟩, ⟨%hm, %hs, #HHm, #Hhs, %Hview⟩, -, #HB, %Hrdnn, -⟩
  cases rd with
  | nil => exact absurd rfl Hrdnn
  | ok ri =>
  ihave #Hpre := http.bodyReader_prefixOk hBodyRead (GoInterface.ok ri) R
    (interface.mkOk (go.GoType.PointerType errors.errorString.ty) #xe) Hrdnn
  iStructNamed Hhv
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_if_destruct
  · -- a `GET`; the path is the handler's
    have Hpe : R.path = go!"/members/hashkv" := Hpath
    rw [Hpe]
    wp_auto
    -- `gcid := r.Header.Get("X-Etcd-Cluster-ID")`
    wp_apply hHeaderGetPtr _ hm hs _ $$ []
    · iframe #
    (try wp_auto)
    wp_if_destruct
    · -- `gcid` empty
      -- `defer r.Body.Close()`; `b, err := io.ReadAll(r.Body)`
      (try wp_auto)
      wp_apply hReadAll (GoInterface.ok ri) (http.bodyReader (GoInterface.ok ri) R)
          (http.bodyFailed (GoInterface.ok ri) R) R.body _ $$ [$Hpre $Hbody] as %sl %err Hres
      · unfold http.ioEOF; iexact Heof
      icases Hres with (⟨%Herr, %ys, Hbody⟩ | ⟨%Herr, Hsl, Hbody⟩)
      · -- the read failed: `400`
        cases err with
        | nil => exact absurd rfl Herr
        | ok ei =>
        wp_auto
        wp_apply hError H _ a R γk _ (W64 400) $$ [$Hw Hhd] as Hw
        · isplitr
          · imodintro; iapply (Hadm _ _ (by decide)); ipureintro; simp
          isplitr
          · ipureintro; decide
          simp only [http.hdrsReady]
          iexists _; iframe
          ipureintro
          exact ⟨Hproto.2.1 R [] Hpath (by simp), http.respHdrsOk_nil⟩
        (try wp_auto)
        wp_apply hClose (GoInterface.ok ri) ri R _ rfl $$ [Hbody] as %cerr -
        · iright; iexact Hbody
        (try wp_auto)
        iframe Htk0 Hrt; unfold http.handlerDone; ileft; iexists _, _; iexact Hw
      subst Herr
      -- `req := &pb.HashKVRequest{}`; `json.Unmarshal(b, req)`
      wp_auto
      irename «$r0» => Hreq
      wp_apply hUnm sl (DFrac.own 1) R.body «$r0_ptr» _ $$ [$Hsl $Hreq] as %uerr ⟨Hsl, Hdec⟩
      · iframe #
      cases uerr with
      | ok ue =>
        -- not a request: logged, `400`
        wp_auto
        wp_apply hZError as %f1 -
        wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1]
        isplitr
        · ipureintro; rfl
        iintro %fsl ⟨-, -⟩
        (try wp_auto)
        wp_apply hWarn hv.lg' _ _ $$ []
        · iframe #
        (try wp_auto)
        wp_apply hError H _ a R γk _ (W64 400) $$ [$Hw Hhd] as Hw
        · isplitr
          · imodintro; iapply (Hadm _ _ (by decide)); ipureintro; simp
          isplitr
          · ipureintro; decide
          simp only [http.hdrsReady]
          iexists _; iframe
          ipureintro
          exact ⟨Hproto.2.1 R [] Hpath (by simp), http.respHdrsOk_nil⟩
        (try wp_auto)
        wp_apply hClose (GoInterface.ok ri) ri R _ rfl $$ [Hbody] as %cerr -
        · ileft; iexact Hbody
        (try wp_auto)
        iframe Htk0 Hrt; unfold http.handlerDone; ileft; iexists _, _; iexact Hw
      | nil =>
      icases Hdec with (⟨%Hc, -⟩ | ⟨-, Hreq⟩)
      · exact absurd rfl Hc.2
      wp_auto
      -- `h.server.KV().HashStorage().HashByRev(req.Revision)`
      try rw [Hhs]
      wp_apply hKV s kv $$ []
      · iframe #
      rw [Hkveq]
      wp_auto
      wp_apply (hA γ) $$ [] as %hsI HhsA
      · iframe #
      iunfold mvcc.api.hashStoreAnswer at HhsA
      icases HhsA with ⟨%hty, %hvv, %Hhseq, #HHBR⟩
      rw [Hhseq]
      wp_auto
      ihave #Hau := Hsrc $$ %(hkvReqRev R)
      iunfold srvApi.auRead at Hau
      ispecialize HHBR $$ %(hkvReqRev R) %(hkvSample Hk (hkvReqRev R))
      rw [show (etcdserverpb.hkvDecode 0 R.body).rev = hkvReqRev R from rfl]
      wp_apply HHBR $$ [$Htk0 $Hrt $Hau] as %kh %cur %herr ⟨Htk0, Hrt, #Herr, Hpost⟩
      cases herr with
      | ok ei =>
        -- `ErrCompacted`, `ErrFutureRev`: logged, `400` of its message
        ihave ⟨%ei', %Heq, #HEm⟩ := mvcc.hashErrOk_errorShort (GoInterface.ok ei) (by simp) $$ Pmv Herr
        cases Heq
        wp_auto
        wp_apply hZInt64 as %f1 -
        wp_apply hZError as %f2 -
        wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2]
        isplitr
        · ipureintro; rfl
        iintro %fsl ⟨-, -⟩
        (try wp_auto)
        wp_apply hWarn hv.lg' _ _ $$ []
        · iframe #
        (try wp_auto)
        wp_apply HEm as %m %Hm
        (try wp_auto)
        wp_apply hError H _ a R γk _ (W64 400) $$ [$Hw Hhd] as Hw
        · isplitr
          · imodintro; iapply (Hadm _ _ (by decide)); ipureintro; simp; omega
          isplitr
          · ipureintro; decide
          simp only [http.hdrsReady]
          iexists _; iframe
          ipureintro
          exact ⟨Hproto.2.1 R [] Hpath (by simp), http.respHdrsOk_nil⟩
        (try wp_auto)
        wp_apply hClose (GoInterface.ok ri) ri R _ rfl $$ [Hbody] as %cerr -
        · ileft; iexact Hbody
        (try wp_auto)
        iframe Htk0 Hrt; unfold http.handlerDone; ileft; iexists _, _; iexact Hw
      | nil =>
      -- the response; `json.Marshal(resp)` (no error)
      wp_auto
      irename «$r0» => Hresp
      irename «$v0» => Hrh
      ihave #Hbody200 := hkvBodyOk_of_sample Hk R kh cur $$ Hpost
      wp_apply hMarB «$r0_ptr» (DFrac.own 1) _ (DFrac.own 1) _ $$ [$Hresp $Hrh] as %rsl ⟨-, -, Hrsl⟩
      (try wp_auto)
      -- `w.Header().Set("X-Etcd-Cluster-ID", h.server.Cluster().ID().String())`
      try rw [Hhs]
      wp_apply hCluster s cl $$ []
      · iframe #
      (try wp_auto)
      wp_apply hID cl cid $$ []
      · iframe #
      haveI : go.NotInterface go.uint64 := ⟨by unfold go.uint64; trivial⟩
      wp_apply hIDString cid as %cs2 %Hcs2
      wp_apply hRespHeader _ wi [] rfl $$ [$Hhd] as %hm1 ⟨Hhm1, Hhcl1⟩
      wp_apply hHeaderSet hm1 [] $$ [$Hhm1] as Hhm1
      ihave Hhd := Hhcl1 $$ Hhm1
      have Hrok1 : http.respHdrsOk (http.hdrSet [] go!"X-Etcd-Cluster-ID" cs2) :=
        respHdrsOk_set_raft _ _ _ (Or.inl rfl) http.respHdrsOk_nil (Hcs2 ▸ idStr_hdrValOk _)
      (try wp_auto)
      -- `w.Header().Set("Content-Type", "application/json")`
      wp_apply hRespHeader _ wi _ rfl $$ [$Hhd] as %hm2 ⟨Hhm2, Hhcl2⟩
      wp_apply hHeaderSet hm2 _ $$ [$Hhm2] as Hhm2
      ihave Hhd := Hhcl2 $$ Hhm2
      (try wp_auto)
      -- `w.Write(respBytes)`: the `200`
      wp_apply hWrite H _ wi a R γk none [] _ _ (DFrac.own 1) rfl $$ [$Hw Hhd $Hrsl]
        as %n %werr ⟨%k, -, Hw, -⟩
      · isplitr
        · imodintro
          rw [Option.getD_none, List.nil_append, hkvJ.hkvRespJsonV_eq _ _ rfl rfl rfl rfl]
          iapply (Hproto.2.2.1 R γk _ Hpath)
          iExactEq Hbody200; rfl
        simp only [http.hdrsReady]
        iexists _; iframe
        ipureintro
        exact ⟨Hproto.2.1 R _ Hpath (hkv_keys_ok cs2),
          http.respHdrsOk_hdrSet _ _ _ Hrok1 (by decide) (by decide)⟩
      (try wp_auto)
      wp_apply hClose (GoInterface.ok ri) ri R _ rfl $$ [Hbody] as %cerr -
      · ileft; iexact Hbody
      (try wp_auto)
      iframe Htk0 Hrt; unfold http.handlerDone; ileft; iexists _, _; iexact Hw

    · -- `gcid` not empty: compared with the cluster's id
      rw [Hhs]
      wp_auto
      wp_apply hID cl cid $$ []
      · iframe #
      haveI : go.NotInterface go.uint64 := ⟨by unfold go.uint64; trivial⟩
      wp_apply hIDString cid as %cs %Hcs
      (try wp_auto)
      wp_if_destruct
      · -- the cluster's id
        -- `defer r.Body.Close()`; `b, err := io.ReadAll(r.Body)`
        (try wp_auto)
        wp_apply hReadAll (GoInterface.ok ri) (http.bodyReader (GoInterface.ok ri) R)
            (http.bodyFailed (GoInterface.ok ri) R) R.body _ $$ [$Hpre $Hbody] as %sl %err Hres
        · unfold http.ioEOF; iexact Heof
        icases Hres with (⟨%Herr, %ys, Hbody⟩ | ⟨%Herr, Hsl, Hbody⟩)
        · -- the read failed: `400`
          cases err with
          | nil => exact absurd rfl Herr
          | ok ei =>
          wp_auto
          wp_apply hError H _ a R γk _ (W64 400) $$ [$Hw Hhd] as Hw
          · isplitr
            · imodintro; iapply (Hadm _ _ (by decide)); ipureintro; simp
            isplitr
            · ipureintro; decide
            simp only [http.hdrsReady]
            iexists _; iframe
            ipureintro
            exact ⟨Hproto.2.1 R [] Hpath (by simp), http.respHdrsOk_nil⟩
          (try wp_auto)
          wp_apply hClose (GoInterface.ok ri) ri R _ rfl $$ [Hbody] as %cerr -
          · iright; iexact Hbody
          (try wp_auto)
          iframe Htk0 Hrt; unfold http.handlerDone; ileft; iexists _, _; iexact Hw
        subst Herr
        -- `req := &pb.HashKVRequest{}`; `json.Unmarshal(b, req)`
        wp_auto
        irename «$r0» => Hreq
        wp_apply hUnm sl (DFrac.own 1) R.body «$r0_ptr» _ $$ [$Hsl $Hreq] as %uerr ⟨Hsl, Hdec⟩
        · iframe #
        cases uerr with
        | ok ue =>
          -- not a request: logged, `400`
          wp_auto
          wp_apply hZError as %f1 -
          wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1]
          isplitr
          · ipureintro; rfl
          iintro %fsl ⟨-, -⟩
          (try wp_auto)
          wp_apply hWarn hv.lg' _ _ $$ []
          · iframe #
          (try wp_auto)
          wp_apply hError H _ a R γk _ (W64 400) $$ [$Hw Hhd] as Hw
          · isplitr
            · imodintro; iapply (Hadm _ _ (by decide)); ipureintro; simp
            isplitr
            · ipureintro; decide
            simp only [http.hdrsReady]
            iexists _; iframe
            ipureintro
            exact ⟨Hproto.2.1 R [] Hpath (by simp), http.respHdrsOk_nil⟩
          (try wp_auto)
          wp_apply hClose (GoInterface.ok ri) ri R _ rfl $$ [Hbody] as %cerr -
          · ileft; iexact Hbody
          (try wp_auto)
          iframe Htk0 Hrt; unfold http.handlerDone; ileft; iexists _, _; iexact Hw
        | nil =>
        icases Hdec with (⟨%Hc, -⟩ | ⟨-, Hreq⟩)
        · exact absurd rfl Hc.2
        wp_auto
        -- `h.server.KV().HashStorage().HashByRev(req.Revision)`
        try rw [Hhs]
        wp_apply hKV s kv $$ []
        · iframe #
        rw [Hkveq]
        wp_auto
        wp_apply (hA γ) $$ [] as %hsI HhsA
        · iframe #
        iunfold mvcc.api.hashStoreAnswer at HhsA
        icases HhsA with ⟨%hty, %hvv, %Hhseq, #HHBR⟩
        rw [Hhseq]
        wp_auto
        ihave #Hau := Hsrc $$ %(hkvReqRev R)
        iunfold srvApi.auRead at Hau
        ispecialize HHBR $$ %(hkvReqRev R) %(hkvSample Hk (hkvReqRev R))
        rw [show (etcdserverpb.hkvDecode 0 R.body).rev = hkvReqRev R from rfl]
        wp_apply HHBR $$ [$Htk0 $Hrt $Hau] as %kh %cur %herr ⟨Htk0, Hrt, #Herr, Hpost⟩
        cases herr with
        | ok ei =>
          -- `ErrCompacted`, `ErrFutureRev`: logged, `400` of its message
          ihave ⟨%ei', %Heq, #HEm⟩ := mvcc.hashErrOk_errorShort (GoInterface.ok ei) (by simp) $$ Pmv Herr
          cases Heq
          wp_auto
          wp_apply hZInt64 as %f1 -
          wp_apply hZError as %f2 -
          wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2]
          isplitr
          · ipureintro; rfl
          iintro %fsl ⟨-, -⟩
          (try wp_auto)
          wp_apply hWarn hv.lg' _ _ $$ []
          · iframe #
          (try wp_auto)
          wp_apply HEm as %m %Hm
          (try wp_auto)
          wp_apply hError H _ a R γk _ (W64 400) $$ [$Hw Hhd] as Hw
          · isplitr
            · imodintro; iapply (Hadm _ _ (by decide)); ipureintro; simp; omega
            isplitr
            · ipureintro; decide
            simp only [http.hdrsReady]
            iexists _; iframe
            ipureintro
            exact ⟨Hproto.2.1 R [] Hpath (by simp), http.respHdrsOk_nil⟩
          (try wp_auto)
          wp_apply hClose (GoInterface.ok ri) ri R _ rfl $$ [Hbody] as %cerr -
          · ileft; iexact Hbody
          (try wp_auto)
          iframe Htk0 Hrt; unfold http.handlerDone; ileft; iexists _, _; iexact Hw
        | nil =>
        -- the response; `json.Marshal(resp)` (no error)
        wp_auto
        irename «$r0» => Hresp
        irename «$v0» => Hrh
        ihave #Hbody200 := hkvBodyOk_of_sample Hk R kh cur $$ Hpost
        wp_apply hMarB «$r0_ptr» (DFrac.own 1) _ (DFrac.own 1) _ $$ [$Hresp $Hrh] as %rsl ⟨-, -, Hrsl⟩
        (try wp_auto)
        -- `w.Header().Set("X-Etcd-Cluster-ID", h.server.Cluster().ID().String())`
        try rw [Hhs]
        wp_apply hCluster s cl $$ []
        · iframe #
        (try wp_auto)
        wp_apply hID cl cid $$ []
        · iframe #
        haveI : go.NotInterface go.uint64 := ⟨by unfold go.uint64; trivial⟩
        wp_apply hIDString cid as %cs2 %Hcs2
        wp_apply hRespHeader _ wi [] rfl $$ [$Hhd] as %hm1 ⟨Hhm1, Hhcl1⟩
        wp_apply hHeaderSet hm1 [] $$ [$Hhm1] as Hhm1
        ihave Hhd := Hhcl1 $$ Hhm1
        have Hrok1 : http.respHdrsOk (http.hdrSet [] go!"X-Etcd-Cluster-ID" cs2) :=
          respHdrsOk_set_raft _ _ _ (Or.inl rfl) http.respHdrsOk_nil (Hcs2 ▸ idStr_hdrValOk _)
        (try wp_auto)
        -- `w.Header().Set("Content-Type", "application/json")`
        wp_apply hRespHeader _ wi _ rfl $$ [$Hhd] as %hm2 ⟨Hhm2, Hhcl2⟩
        wp_apply hHeaderSet hm2 _ $$ [$Hhm2] as Hhm2
        ihave Hhd := Hhcl2 $$ Hhm2
        (try wp_auto)
        -- `w.Write(respBytes)`: the `200`
        wp_apply hWrite H _ wi a R γk none [] _ _ (DFrac.own 1) rfl $$ [$Hw Hhd $Hrsl]
          as %n %werr ⟨%k, -, Hw, -⟩
        · isplitr
          · imodintro
            rw [Option.getD_none, List.nil_append, hkvJ.hkvRespJsonV_eq _ _ rfl rfl rfl rfl]
            iapply (Hproto.2.2.1 R γk _ Hpath)
            iExactEq Hbody200; rfl
          simp only [http.hdrsReady]
          iexists _; iframe
          ipureintro
          exact ⟨Hproto.2.1 R _ Hpath (hkv_keys_ok cs2),
            http.respHdrsOk_hdrSet _ _ _ Hrok1 (by decide) (by decide)⟩
        (try wp_auto)
        wp_apply hClose (GoInterface.ok ri) ri R _ rfl $$ [Hbody] as %cerr -
        · ileft; iexact Hbody
        (try wp_auto)
        iframe Htk0 Hrt; unfold http.handlerDone; ileft; iexists _, _; iexact Hw

      · -- a mismatch: `412`, `ErrClusterIDMismatch`'s message
        ihave Hri : (go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.rafthttpInit : IProp GF) $$ []
        · iapply isPkgInit_access $$ Praft
        icases Hri with ⟨-, -, -, -, -, -, -, #HCM, -⟩
        iunfold errorsNewVar at HCM
        icases HCM with ⟨%xCM, #HxCM, #HECM⟩
        wp_auto
        wp_apply HECM
        wp_apply hError H _ a R γk _ (W64 412) $$ [$Hw Hhd] as Hw
        · isplitr
          · imodintro; iapply (Hadm _ _ (by decide)); ipureintro; simp
          isplitr
          · ipureintro; decide
          simp only [http.hdrsReady]
          iexists _; iframe
          ipureintro
          exact ⟨Hproto.2.1 R [] Hpath (by simp), http.respHdrsOk_nil⟩
        (try wp_auto)
        iframe Htk0 Hrt; unfold http.handlerDone; ileft; iexists _, _; iexact Hw
  · -- not a `GET`: `w.Header().Set("Allow", "GET")`, `405`
    wp_apply hRespHeader _ wi [] rfl $$ [$Hhd] as %hm' ⟨Hhm', Hhcl⟩
    wp_apply hHeaderSet hm' [] $$ [$Hhm'] as Hhm'
    ihave Hhd := Hhcl $$ Hhm'
    wp_apply hError H _ a R γk $$ [$Hw Hhd] as Hw
    · isplitr
      · imodintro; iapply (Hadm _ _ (by decide)); ipureintro; simp
      isplitr
      · ipureintro; decide
      simp only [http.hdrsReady]
      iexists _; iframe
      ipureintro
      refine ⟨Hproto.2.1 R _ Hpath ?_, ?_⟩
      · intro kv hkv; simp [http.hdrSet] at hkv; subst hkv
        exact List.mem_map_of_mem (f := http.canonKey)
          (show go!"Allow" ∈ [go!"Allow", go!"X-Etcd-Cluster-ID", go!"Content-Type"] by decide)
      · exact respHdrsOk_set_raft _ _ _ (Or.inr (Or.inl rfl)) http.respHdrsOk_nil (by decide)
    (try wp_auto)
    iframe Htk0 Hrt; unfold http.handlerDone; ileft; iexists _, _; iexact Hw

end proof

end EtcdGrove
end Perennial
