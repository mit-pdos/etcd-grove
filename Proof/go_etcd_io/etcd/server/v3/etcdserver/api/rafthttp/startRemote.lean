/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/startRemote.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.startRemote
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.newPeerStatus
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.newURLPicker
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.pipeline__start

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions]

set_option maxHeartbeats 4000000 in
theorem rafthttp.startRemote.wp_proof
    (hNewStatus : rafthttp.newPeerStatus.spec (GF := GF) (hG := hG))
    (hNewPicker : rafthttp.newURLPicker.spec (GF := GF) (hG := hG))
    (hPipeStart : rafthttp.pipeline.start.spec (GF := GF) (hG := hG)) :
    rafthttp.startRemote.spec (GF := GF) (hG := hG) := by
  intro Rh t lid γd R urls uvs pid Hne Hurls Hmem Hnp Hpm
  wp_start as ⟨#Htr, #Hus⟩
  iapply wp_fupd
  ihave #Htr' := Htr
  iunfold trFixed at Htr'
  icases Htr' with ⟨%lg, %ls, %ss, %turls, %tuvs, %cid, %r, %ec, %srt, %prt, %drf, %ppr, %spr, #Hlg, #Hlgz,
    #Hlid, #HtURLs, #Htuvs, #Hcid, #Hr, #Hraft, #Hec, #Hsrt, #Hsrtok, #Hprt, #Hprtok, #Hdrf, #Hls,
    %Hlsnn, #Hss, %Hssnn, #HssI, #Hppr, #Hspr, #Hreg, #Hpreg0, #HPfx, %HmemU, #HrPool, #Hpvs⟩
  ihave %Hlgnn := zapLoggerOk_ne_null _ $$ Hlgz
  obtain ⟨Hmem, Hturls⟩ := HmemU
  have Hpp : Rh.member pid ∧ pid ≠ lid := ⟨Hpm, fun h => Hnp h.symm⟩
  ihave #Hpreg := Hpreg0 $$ %pid %Hpp
  wp_auto
  wp_apply hNewPicker urls uvs (peerURL Rh pid) Hne Hurls $$ [] as %pk #Hpk
  · iframe #
  (try wp_auto)
  wp_apply hNewStatus lg lid pid $$ [$Hlgz] as %ps #Hps
  (try wp_auto)
  obtain ⟨pl, hpl⟩ : ∃ pl : Loc, pl = «$r0_ptr» := ⟨_, rfl⟩
  subst hpl
  iStructNamedSuffix «$r0» "P"
  ipersist peerIDP; ipersist trP; ipersist pickerP; ipersist statusP; ipersist raftP
  ipersist errorcP; ipersist followerStatsP
  imod sync.init_WaitGroup (sync.join.wgjN.@"wg") (pl.[rafthttp.pipeline, go!"wg"]) $$ wgP
    with ⟨%γwg, Hwg⟩
  imod sync.join.init _ γwg $$ Hwg with Hwg
  wp_apply hPipeStart Rh pl pid R $$ [msgcP stopcP Hwg] as Hpl
  · iframe
    iunfold pipeFixed
    iexists t, pk, ec, lg, turls, tuvs, lid, cid, prt, ps, null, r, lid, γd
    ihave #Hfso : (⌜(null : Loc) = null⌝ ∨ v2stats.isFollowerStats (GF := GF) null) $$ []
    · ileft; ipureintro; rfl
    iframe #
    isplitr
    · ipureintro; exact ⟨Hmem, Hnp⟩
    ipureintro; exact Hturls
  ihave #Hph : pipeHandleOk Rh pl pid R $$ [Hpl]
  · iunfold pipeStarted at Hpl
    icases Hpl with ⟨#Hph, -⟩
    iexact Hph
  (try wp_auto)
  irename «$r0» => Hg
  generalize «$r0_ptr» = g at *
  iStructNamed Hg
  ipersist lg; ipersist localID; ipersist id; ipersist status; ipersist pipeline
  -- (J8a-7) the remote's lock over `paused`
  imod sync.init_Mutex (remoteLockInv g) ⊤ (g.[rafthttp.remote, go!"mu"]) $$ mu [paused]
    with #Hgmu
  · inext; iunfold remoteLockInv; iexists _; iframe
  imodintro
  iapply HΦ
  isplitr
  · iunfold remoteOk
    iexists lg, ps, pl
    iframe #
  iunfold remoteStop
  iexists pl
  iframe; iframe #

end proof

end EtcdGrove
end Perennial
