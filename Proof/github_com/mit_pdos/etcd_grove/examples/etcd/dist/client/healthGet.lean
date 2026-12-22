/- Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/healthGet.lean` (as rafthttp's `snapshotSender.post`). Lean-first. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.healthGet
public import Perennial.Spec.context.Background
public import Spec.context.WithCancelBackground
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem healthGet.wp_proof
    (hURLString : http.URLString_spec (GF := GF))
    (hNewRequest : http.NewRequest_spec (GF := GF))
    (hWithContext : http.WithContext_spec (GF := GF))
    (hClose : http.RespCloseAny_spec (GF := GF))
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWithCancel : context.WithCancelBackground.spec (GF := GF) (hG := hG)) :
    healthGet.spec (GF := GF) (hG := hG) := by
  intro tr hep path P t hhost hpath hstr
  wp_start as ⟨#Htr, #Hp, Htk, #Hrq⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Purl : isPkgInit (PROP := IProp GF) pkg_id.net.url $$ []
  · iPkgInit
  iunfold healthTransport at Htr
  icases Htr with ⟨#Hnp, #Hrt⟩
  let H : http.HttpNet GF := ⟨fun _ => P⟩
  ihave #HrtH := Hrt $$ %H
  iunfold http.roundTripperOk at HrtH
  icases HrtH with ⟨%ti, %Hti, -, #HRT⟩
  simp only [interface.mkOk] at Hti
  injection Hti with Hti
  subst Hti
  simp only
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  have he : ([] : GoString) = stringToGoString "" := by simp [stringToGoString]
  wp_apply hURLString u_ptr (DFrac.own 1) _ rfl he rfl he he he he rfl rfl $$ [$Purl $u] as u
  (try wp_auto)
  wp_apply (hNewRequest go!"GET" _ GoInterface.nil (.fixed []) hep path (Or.inl rfl) hhost hpath (Or.inr rfl))
    $$ [] as %req ⟨Hreq, Hbody⟩
  · rw [http.bodyHas_fixed]
    unfold http.readerHas
    ileft
    ipureintro; exact ⟨rfl, rfl⟩
  (try wp_auto)
  wp_apply wp_Background
  (try wp_auto)
  wp_apply hWithCancel as %ctx %γc %cancel ⟨#Hcancel, #Hctx, #Hbgc⟩
  (try wp_auto)
  wp_apply (hWithContext req _ (.fixed []) ctx) $$ [$Hreq $Hbody] as %req' ⟨Hreq, Hbody, #Hrctx⟩
  (try wp_auto)
  ihave #Hrbg : http.reqCtxBg req' $$ []
  · iunfold http.reqCtxBg
    iexists ctx
    iframe #
  ihave #HRT' := HRT $$ %req' %(http.getReq hep path) %t %(http.Body.fixed [])
  wp_apply HRT' $$ [Hreq Hbody Htk]
    as %resp %err ⟨-, Hres⟩
  · iframe Hbody Hrbg Htk
    isplitl [Hreq]
    · iExactEq Hreq; rfl
    isplitl []
    · ipureintro; exact hstr
    isplitl []
    · iunfold http.httpProtoAt
      isplitl []
      · iExactEq Hp; rfl
      iunfold http.proxyOk
      iright; iexact Hnp
    iexact Hrq
  (try wp_auto)
  iunfold context.cancelSpec at Hcancel
  icases Hres with (⟨%Herr, -, -⟩ | ⟨%Hnil, %st, %rd, #Hra, #Hrw, -, #Hrc⟩)
  · cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    (try wp_auto)
    wp_apply Hcancel
    · imodintro; itrivial
    iintro -
    (try wp_auto)
    iapply HΦ
    iintro %h; exact absurd h (by decide)
  subst Hnil
  iunfold http.respAt at Hra
  icases Hra with ⟨#Hst, -, #Hbd, %Hrd⟩
  cases rd with
  | nil => exact absurd rfl Hrd
  | ok ri => ?_
  (try wp_auto)
  wp_apply (hClose (GoInterface.ok ri) ri rfl) $$ [$Hrc] as %cerr -
  (try wp_auto)
  wp_apply Hcancel
  · imodintro; itrivial
  iintro -
  (try wp_auto)
  iapply HΦ
  iintro -
  iexact Hrw

end

end etcd_dist_client
end EtcdGrove
end Perennial
