/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/downgradeEnabledHandler__ServeHTTP.lean`.
Lean-first (no Rocq counterpart); #85 (2026-12-04).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.downgradeEnabledHandler__ServeHTTP
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__DowngradeInfo
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__ID
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout
public import Spec.strconv.FormatBool
public import Spec.fmt.SprintfArgs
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

/-- The downgrade handler's response headers: of its three keys, so the protocol's, and Go carries
them unchanged. -/
theorem dg_hdrs_ok (P : http.Proto GF) (hP : dgProtoOk P) (R : http.HReq) (hp : R.path = dgPath)
    (hs : List (GoString × GoString))
    (hk : ∀ kv ∈ hs, kv.1 ∈ [go!"Allow", go!"X-Etcd-Cluster-ID", go!"Content-Type"].map http.canonKey)
    (hok : http.respHdrsOk hs) : P.rhdr R hs ∧ http.respHdrsOk hs :=
  ⟨hP.2 R hs hp hk, hok⟩

/-- A key of the handler's, canonicalized, is among its keys'. -/
theorem dg_key_mem (k : GoString)
    (hk : k ∈ [go!"Allow", go!"X-Etcd-Cluster-ID", go!"Content-Type"]) :
    http.canonKey k ∈ [go!"Allow", go!"X-Etcd-Cluster-ID", go!"Content-Type"].map http.canonKey :=
  List.mem_map_of_mem hk

/-- A pair of the headers after `Set` was there before, or is the one set. -/
theorem mem_hdrSet (hs : List (GoString × GoString)) (k v : GoString) (kv : GoString × GoString)
    (h : kv ∈ http.hdrSet hs k v) : kv ∈ hs ∨ kv = (http.canonKey k, v) := by
  unfold http.hdrSet at h
  rcases List.mem_append.1 h with h | h
  · exact Or.inl (List.mem_filter.1 h).1
  · exact Or.inr (List.mem_singleton.1 h)

set_option maxHeartbeats 4000000 in
theorem downgradeEnabledHandler.ServeHTTP.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hRespHeader : http.RespHeader_spec (GF := GF))
    (hHeaderSet : http.HeaderSet_spec (GF := GF))
    (hError : ∀ H : http.HttpNet GF, http.Error_spec H)
    (hWrite : ∀ H : http.HttpNet GF, http.respWrite_spec H)
    (hID : membership.RaftCluster.ID.spec (GF := GF) (hG := hG))
    (hIDString : types.ID.String.spec (GF := GF) (hG := hG))
    (hReqT : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (hDI : EtcdServer.DowngradeInfo.spec (GF := GF) (hG := hG))
    (hFB : strconv.FormatBool.spec (GF := GF) (hG := hG))
    (hSprintf : fmt.SprintfArgs.spec (GF := GF) (hG := hG)) :
    downgradeEnabledHandler.ServeHTTP.spec (GF := GF) (hG := hG) := by
  intro H a s γr F h wi r R γk rd Hproto Hpath
  iintro #Hpkg #Hh #HR Hw Hhd Hrrd
  iunfold dgHandlerOk at Hh
  icases Hh with ⟨%hv, %cl, #Hhv, #Hclf, %Hhvs, #Hsrv⟩
  ihave #Hsrv' := Hsrv
  iunfold dgSrvOk at Hsrv'
  icases Hsrv' with ⟨%cl', %cid, %et, %tm, %rdp, #Hclf', #Hrc, #Hcid, #Het, #Htm, #Hread, #HisRead⟩
  icombine Hclf Hclf' gives %Hcleq
  subst Hcleq
  obtain ⟨Hhs, Hhc⟩ := Hhvs
  ihave #Pmem : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Ptypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Phttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pcfg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Pstrconv : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  ihave #Pfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  rw [method_unfold (t := go.GoType.PointerType downgradeEnabledHandler.ty) (m := go!"ServeHTTP")]
  -- the reader slot comes under a later (what the peer mux can lend): the call's first step strips it
  wp_pure_lc Hlc
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc Hrrd with Hrrd
  wp_pures
  iunfold http.reqAt at HR
  icases HR with ⟨#HMeth, ⟨%u, #HU, #HUP, -⟩, -, -, -, -, -⟩
  iStructNamed Hhv
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_if_destruct
  · -- a `GET`: `w.Header().Set("X-Etcd-Cluster-ID", h.cluster.ID().String())`
    rw [Hhc, Hhs]
    wp_auto
    wp_apply hID cl cid $$ []
    · iframe #
    haveI : go.NotInterface go.uint64 := ⟨by unfold go.uint64; trivial⟩
    wp_apply hIDString cid as %cs %Hcs
    wp_apply hRespHeader _ wi [] rfl $$ [$Hhd] as %hm ⟨Hhm, Hhcl⟩
    wp_apply hHeaderSet hm [] $$ [$Hhm] as Hhm
    ihave Hhd := Hhcl $$ Hhm
    have Hrok1 : http.respHdrsOk (http.hdrSet [] go!"X-Etcd-Cluster-ID" cs) :=
      respHdrsOk_set_raft _ _ _ (Or.inl rfl) http.respHdrsOk_nil (Hcs ▸ idStr_hdrValOk _)
    have Hk1 : ∀ kv ∈ http.hdrSet [] go!"X-Etcd-Cluster-ID" cs,
        kv.1 ∈ [go!"Allow", go!"X-Etcd-Cluster-ID", go!"Content-Type"].map http.canonKey := by
      intro kv hkv; simp [http.hdrSet] at hkv; subst hkv; exact dg_key_mem go!"X-Etcd-Cluster-ID" (by decide)
    (try wp_auto)
    -- the path is the handler's
    have Hpe : R.path = go!"/downgrade/enabled" := Hpath
    rw [Hpe]
    wp_auto
    -- `ctx, cancel := context.WithTimeout(context.Background(), h.server.Cfg.ReqTimeout())`
    wp_apply context.wp_Background
    wp_apply hReqT (structFieldRef EtcdServer go!"Cfg" s) et tm as %tmo -
    · iframe #
    wp_apply (_root_.Perennial.context.wp_WithTimeout_Background tmo) $$ []
      as %cctx %γc %cancel %dl ⟨#Hcancel, #Hcctx, -⟩
    (try wp_auto)
    -- `h.server.read.LinearizableReadNotify(ctx)`, with the read loop's slot, at the committed index `0`
    ihave #HpkR : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
    · iPkgInit
    ihave #HisRead' := isReadNotify_ctx _ _ _ $$ HpkR HisRead
    iunfold isReadNotifyCtx at HisRead'
    iunfold srvReadReader at Hrrd
    icases Hrrd with ⟨%rd', #Hrd0, Hrrd⟩
    icombine Hread Hrd0 gives %Hrdeq
    subst Hrdeq
    imod (monoNatLbOwn_0 (GF := GF) γr.committed) with #H0
    ihave #Hc0 : committedAtLeast γr (W64 0) $$ []
    · unfold committedAtLeast; ileft
      rw [show uint.nat (W64 0) = 0 from rfl]
      iexact H0
    imod saved_pred_alloc (fun (_ : List EntryModel) => iprop(True)) DFrac.discard trivial
      with ⟨%g, #Hg⟩
    ihave #Hdep : kvDep (GF := GF) γr.kv (fun (_ : List EntryModel) => iprop(True)) F $$ []
    · iunfold kvDep; iright; ipureintro; rfl
    wp_apply HisRead' $$ %cctx %_ %(W64 0) %g %(fun (_ : List EntryModel) => iprop(True)) [Hrrd]
      as %rerr ⟨Hrrd, -, #Hre, -⟩
    · iframe Hdep Hg Hc0; iframe Hrrd; iunfold mvcc.txnCtx; iright; iexact Hcctx
    ihave Hrrd : srvReadReader s γr $$ [Hrrd]
    · iunfold srvReadReader; iexists _; iframe Hread Hrrd
    (try wp_auto)
    cases rerr with
    | ok rei =>
      -- the read failed: `http.Error(w, fmt.Sprintf("failed linearized read: %v", err), 500)`
      (try wp_auto)
      wp_apply wp_slice_literal (V := GoInterface) [GoInterface.ok rei]
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      (try wp_auto)
      wp_apply hSprintf (go!"failed linearized read: %v")
        [.lit go!"failed linearized read: ", .dir none _root_.Perennial.fmt.verb_v] _ _
        [.method fun _ => True] (DFrac.own 1) (by fmt_encode) (by fmt_fits) $$ [Hasl] as %msg -
      · iframe
        iapply BigSepL2.bigSepL2_cons.2
        isplitl
        · iapply readErrIs_isArg rei $$ Perr Hre
        · iapply BigSepL2.bigSepL2_nil.2; itrivial
      (try wp_auto)
      wp_apply hError H _ a R γk $$ [$Hw Hhd] as Hw
      · isplitr
        · imodintro; iapply (Hproto.1 R γk _ _ Hpath (by decide))
        isplitr
        · ipureintro; decide
        simp only [http.hdrsReady]
        iexists _; iframe
        ipureintro
        exact dg_hdrs_ok _ Hproto R Hpath _ Hk1 Hrok1
      (try wp_auto)
      wp_apply Hcancel
      (try wp_auto)

      iframe Hrrd; unfold http.handlerDone; ileft; iexists _, _; iexact Hw
    | nil =>
      -- `enabled := h.server.DowngradeInfo().Enabled`
      (try wp_auto)
      wp_apply hDI s cl as %d ⟨%tv, %en, Hd, -⟩
      · iframe #
      (try wp_auto)
      -- `w.Header().Set("Content-Type", "text/plain")`
      wp_apply hRespHeader _ wi _ rfl $$ [$Hhd] as %hm2 ⟨Hhm2, Hhcl2⟩
      wp_apply hHeaderSet hm2 _ $$ [$Hhm2] as Hhm2
      ihave Hhd := Hhcl2 $$ Hhm2
      (try wp_auto)
      -- `w.Write([]byte(strconv.FormatBool(enabled)))`
      wp_apply hFB en as %bs %Hbs
      (try wp_auto)
      wp_apply wp_string_to_bytes bs as %bsl ⟨Hbsl, -⟩
      (try wp_auto)
      wp_apply hWrite H _ wi a R γk none [] _ _ (DFrac.own 1) rfl $$ [$Hw Hhd $Hbsl]
        as %n %werr ⟨%k, -, Hw, -⟩
      · isplitr
        · imodintro; iapply (Hproto.1 R γk _ _ Hpath (by decide))
        simp only [http.hdrsReady]
        iexists _; iframe
        ipureintro
        refine dg_hdrs_ok _ Hproto R Hpath _ ?_ ?_
        · intro kv hkv
          rcases mem_hdrSet _ _ _ _ hkv with hkv | hkv
          · exact Hk1 kv hkv
          · subst hkv; exact dg_key_mem go!"Content-Type" (by decide)
        · exact http.respHdrsOk_hdrSet _ _ _ Hrok1 (by decide) (by decide)
      (try wp_auto)
      wp_apply Hcancel
      (try wp_auto)

      iframe Hrrd; unfold http.handlerDone; ileft; iexists _, _; iexact Hw
  · -- not a `GET`: `w.Header().Set("Allow", "GET")`, `405`
    wp_apply hRespHeader _ wi [] rfl $$ [$Hhd] as %hm ⟨Hhm, Hhcl⟩
    wp_apply hHeaderSet hm [] $$ [$Hhm] as Hhm
    ihave Hhd := Hhcl $$ Hhm
    wp_apply hError H _ a R γk $$ [$Hw Hhd] as Hw
    · isplitr
      · imodintro; iapply (Hproto.1 R γk _ _ Hpath (by decide))
      isplitr
      · ipureintro; decide
      simp only [http.hdrsReady]
      iexists _; iframe
      ipureintro
      refine dg_hdrs_ok _ Hproto R Hpath _ ?_ ?_
      · intro kv hkv; simp [http.hdrSet] at hkv; subst hkv; exact dg_key_mem go!"Allow" (by decide)
      · exact respHdrsOk_set_raft _ _ _ (Or.inr (Or.inl rfl)) http.respHdrsOk_nil (by decide)
    (try wp_auto)
    iframe Hrrd; unfold http.handlerDone; ileft; iexists _, _; iexact Hw

end proof

end EtcdGrove
end Perennial
