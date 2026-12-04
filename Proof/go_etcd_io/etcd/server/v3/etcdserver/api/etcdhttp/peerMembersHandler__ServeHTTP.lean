/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/peerMembersHandler__ServeHTTP.lean` at etcd's
cluster contract (`etcdhttp.rcClusterOk`, `MembersDefs.lean`). (#85, 2026-12-04; DRAFT: the members'
`Encode` is a `sorry` until the encoding/json model encodes a `[]*T`, #85 7423307365, M1.)
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMembersHandler__ServeHTTP
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.allowMethod
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.MembersDefs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__ID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__Members
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Warn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Pipe

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

set_option maxHeartbeats 4000000 in
theorem etcdhttp.peerMembersHandler.ServeHTTP.wp_proof
    (hAllow : etcdhttp.allowMethod.spec (GF := GF) (hG := hG))
    (hRespHeader : http.RespHeader_spec (GF := GF))
    (hHeaderSet : http.HeaderSet_spec (GF := GF))
    (hError : ∀ H : http.HttpNet GF, http.Error_spec H)
    (hID : membership.RaftCluster.ID.spec (GF := GF) (hG := hG))
    (hIDStr : types.ID.String.spec (GF := GF) (hG := hG))
    (hMembers : membership.RaftCluster.Members.spec (GF := GF) (hG := hG))
    (hZapErr : zap.Error.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    etcdhttp.peerMembersHandler.ServeHTTP.spec (GF := GF) (hG := hG) etcdhttp.rcClusterOk := by
  intro H a Rs hl hv wi r R γk rd Hproto Hhost
  iintro #Hpkg #Hhl #Hlg #Hcl #HR Htk Hbody Hw Hhd %Hfl HRs
  iunfold etcdhttp.rcClusterOk at Hcl
  icases Hcl with ⟨%l, %RM, %cid, %Hcl, #Hrc, #Hcid⟩
  rw [method_unfold (t := go.GoType.PointerType
    go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMembersHandler.ty) (m := go!"ServeHTTP")]
  wp_pures
  iStructNamed Hhl
  wp_auto
  -- the protocol admits the handler's headers: canonical keys among `Allow`, `X-Etcd-Cluster-Id`, `Content-Type`
  have Hrh : ∀ hs, (∀ kv ∈ hs, kv.1 ∈ [go!"Allow", go!"X-Etcd-Cluster-Id", go!"Content-Type"]) →
      (H.proto a).rhdr R hs := fun hs h => Hproto.1.2 R hs h
  -- `if !allowMethod(w, r, "GET") { return }`
  wp_apply (hAllow H a wi r R γk rd [] go!"GET" (fun _ => ⟨Hproto.1.1 R γk _ _ (by simp),
      Hrh _ (by intro kv hkv; simp [http.hdrSet] at hkv; subst hkv; decide),
      http.respHdrsOk_hdrSet _ _ _ http.respHdrsOk_nil (by decide) (by decide)⟩))
    $$ [$HR $Hw $Hhd] as %ok Hok
  icases Hok with (⟨%Hok, Hw, Hhd⟩ | ⟨%Hok, Hw⟩)
  rotate_left
  · -- not a `GET`: `405`, returned
    rw [Hok.1]
    wp_auto
    iframe HRs
    unfold http.handlerDone; ileft; iexists _, _; iexact Hw
  rw [Hok.1]
  wp_auto
  -- `w.Header().Set("X-Etcd-Cluster-ID", h.cluster.ID().String())`
  ihave #Pmem : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Ptypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Phttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
  · iPkgInit
  rw [Hcl]
  wp_auto
  wp_apply hID l cid $$ []
  · iframe #
  try wp_auto
  wp_apply hIDStr cid $$ [] as %sid %Hsid
  try wp_auto
  wp_apply hRespHeader (GoInterface.ok wi) wi [] rfl $$ [$Hhd] as %hm ⟨Hhm, Hhback⟩
  try wp_auto
  wp_apply hHeaderSet hm [] _ _ $$ [$Hhm] as Hhm
  ihave Hhd := Hhback $$ Hhm
  try wp_auto
  -- `if r.URL.Path != peerMembersPath { http.Error(w, "bad path", 400); return }`
  ihave #HR' := HR
  iunfold http.reqAt at HR'
  icases HR' with ⟨#HMeth, ⟨%u, #HU, #HUP⟩, -, -, #HB, %Hrdnn⟩
  wp_auto
  have Hhs1 : (H.proto a).rhdr R (http.hdrSet [] go!"X-Etcd-Cluster-ID" sid) ∧
      http.respHdrsOk (http.hdrSet [] go!"X-Etcd-Cluster-ID" sid) :=
    ⟨Hrh _ (by intro kv hkv; simp [http.hdrSet] at hkv; subst hkv; dsimp only; decide),
     http.respHdrsOk_hdrSet _ _ _ http.respHdrsOk_nil (by decide)
       (by rw [Hsid]; exact idStr_hdrValOk _)⟩
  wp_if_destruct
  · -- `ms := h.cluster.Members()`
    wp_apply hMembers l RM $$ [] as %msl ⟨%ms, Hms⟩
    · iframe #
    try wp_auto
    -- `w.Header().Set("Content-Type", "application/json")`
    wp_apply hRespHeader (GoInterface.ok wi) wi _ rfl $$ [$Hhd] as %hm2 ⟨Hhm, Hhback⟩
    try wp_auto
    wp_apply hHeaderSet hm2 _ _ _ $$ [$Hhm] as Hhm
    ihave Hhd := Hhback $$ Hhm
    try wp_auto
    -- `json.NewEncoder(w).Encode(ms)`: the encoding/json model encodes no `[]*T` yet (#85 7423307365, M1)
    sorry
  · -- not `/members`: `400`, returned
    wp_apply hError H _ a R γk _ (W64 400) $$ [$Hw Hhd] as Hw
    · isplitr
      · imodintro; iapply (Hproto.1.1 R γk (W64 400) _ (by simp))
      isplitr
      · ipureintro; decide
      simp only [http.hdrsReady]
      iexists _; iframe; ipureintro; exact Hhs1
    try wp_auto
    iframe HRs
    unfold http.handlerDone; ileft; iexists _, _; iexact Hw

end proof

end EtcdGrove
end Perennial
