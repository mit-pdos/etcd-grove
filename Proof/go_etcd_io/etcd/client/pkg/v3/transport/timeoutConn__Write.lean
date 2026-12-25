/-
The proof of `timeoutConn.Write`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn__Write
public import Spec.time.NowLoc
public import Perennial.Proof.time

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
variable [π : NetProtoGS]

theorem transport.timeoutConn.Write.wp_proof
    (hNow : time.Now.specLoc (GF := GF) (hG := hG)) :
    transport.timeoutConn.Write.spec (GF := GF) (hG := hG) := by
  intro γ c cii wt rt cn P Q D S Rd W p dq xs
  wp_start as ⟨#Hc, HS, Hp, #HQ⟩
  iunfold transport.isTimeoutConn at Hc
  icases Hc with ⟨#HConn, #Hwt, -, #Hm, -⟩
  iunfold connMethodsOk at Hm
  icases Hm with ⟨-, -, -, #HR, -, -, -, #HD, -⟩
  iunfold connWriteOk at HR
  iunfold deadlineMethodOk at HD
  wp_auto
  wp_if_destruct
  · wp_apply hNow as %tm -
    wp_apply _root_.Perennial.time.Time.wp_Add as %tm' -
    wp_bind (App (Val #(methods cii.ty go!"SetWriteDeadline" cii.v)) (Val #tm'))
    iapply HD $$ %tm' []
    · itrivial
    iintro !> %e #He
    iunfold connErrOrNil at He
    icases He with (%h | #He)
    · subst h
      wp_auto
      wp_bind (App (Val #(methods cii.ty go!"Write" cii.v)) (Val #p))
      iapply HR $$ %W %p %dq %xs [HS Hp]
      · iframe HS Hp HQ
      iintro !> %n %err H
      wp_auto
      iapply HΦ $$ H
    · ihave #He' := connErrOk_netErrOk _ $$ He
      ihave %hne := netErrOk_ne_nil _ $$ He'
      obtain ⟨ei, rfl⟩ : ∃ ei, e = GoInterface.ok ei := by
        cases e with
        | nil => exact absurd rfl hne
        | ok ei => exact ⟨ei, rfl⟩
      wp_auto
      iapply HΦ
      iexists []
      simp only [List.append_nil, List.nil_append, List.length_nil, List.drop_zero]
      iframe HS Hp
      isplit
      · ipureintro; exact ⟨List.nil_prefix, rfl, fun h => absurd h hne⟩
      unfold connErrOrNil
      iright; iexact He
  · wp_bind (App (Val #(methods cii.ty go!"Write" cii.v)) (Val #p))
    iapply HR $$ %W %p %dq %xs [HS Hp]
    · iframe HS Hp HQ
    iintro !> %n %err H
    wp_auto
    iapply HΦ $$ H

end proof

end EtcdGrove
end Perennial
