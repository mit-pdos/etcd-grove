/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/aaPermitted.lean`: `err` is compared with
`rpctypes`' two variables (`errPermissionDenied_of_init`, `errUserEmpty_of_init`); an equal error has the variable's
description, which `aaNotRefused` excludes. Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaPermitted
public import Proof.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdErrorVar
public import Proof.errors.EtcdErrorCmp
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcd_dist.authd

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem aaPermitted.wp_proof : aaPermitted.spec (GF := GF) (hG := hG) := by
  intro _ err who anon req htyped hnr
  wp_start
  ihave #Hrpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave ⟨%xP, #HP, %HdP⟩ := errPermissionDenied_of_init $$ Hrpc
  ihave ⟨%xU, #HU, %HdU⟩ := errUserEmpty_of_init $$ Hrpc
  wp_auto
  cases err with
  | nil =>
    simp only [interface.mkOk]
    wp_auto
    cases anon <;>
    · wp_auto
      iapply HΦ
      itrivial
  | ok ii =>
    haveI := etcdError_checkComparable (GF := GF) (hlc := HasLC.hasLC)
    haveI := fun x y => etcdError_eq_pureWp (GF := GF) (hlc := HasLC.hasLC) x y
    by_cases hty : ii.ty = go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty
    · obtain ⟨x, hx⟩ := htyped ii rfl hty
      obtain ⟨ity, iv⟩ := ii
      simp only at hty hx
      subst hty hx
      have hn := hnr x rfl
      have h1 : ¬ x = xP := fun h => hn.1 (by rw [h]; exact HdP)
      simp only [interface.mkOk, ↓reduceIte]
      wp_auto
      simp only [h1, decide_false]
      wp_auto
      cases anon
      · wp_auto
        iapply HΦ
        itrivial
      · have h2 : ¬ x = xU := fun h => hn.2 rfl (by rw [h]; exact HdU)
        (try simp only [interface.mkOk, ↓reduceIte])
        wp_auto
        (try simp only [interface.mkOk, ↓reduceIte])
        (try wp_auto)
        simp only [h2, decide_false]
        wp_auto
        iapply HΦ
        itrivial
    · simp only [interface.mkOk, hty, ↓reduceIte]
      wp_auto
      cases anon
      · wp_auto
        iapply HΦ
        itrivial
      · (try simp only [interface.mkOk, hty, ↓reduceIte])
        wp_auto
        (try simp only [hty, ↓reduceIte])
        (try wp_auto)
        iapply HΦ
        itrivial

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
