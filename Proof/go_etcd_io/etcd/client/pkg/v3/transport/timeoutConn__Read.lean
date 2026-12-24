/-
The proof of `timeoutConn.Read`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn__Read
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

theorem transport.timeoutConn.Read.wp_proof
    (hNow : time.Now.specLoc (GF := GF) (hG := hG)) :
    transport.timeoutConn.Read.spec (GF := GF) (hG := hG) := by
  intro cii wt rt Rd ed R p xs
  wp_start as ⟨#HR, #HD, %hpos, HP, Hp⟩
  iunfold connReadOk at HR
  iunfold deadlineMethodOk at HD
  wp_auto
  wp_if_destruct
  · wp_apply hNow as %tm -
    wp_apply _root_.Perennial.time.Time.wp_Add as %tm' -
    wp_bind (App (Val #(methods cii.ty go!"SetReadDeadline" cii.v)) (Val #tm'))
    iapply HD $$ %tm' []
    · itrivial
    iintro !> %e #He
    iunfold connErrOrNil at He
    icases He with (%h | #He)
    · subst h
      wp_auto
      wp_bind (App (Val #(methods cii.ty go!"Read" cii.v)) (Val #p))
      iapply HR $$ %ed %R %p %xs [HP Hp]
      · iframe HP Hp
        ipureintro; exact hpos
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
      unfold connReadPost
      iexists [], ed
      simp only [List.append_nil, List.nil_append, List.length_nil, List.drop_zero]
      iframe HP Hp
      isplit
      · ipureintro; exact ⟨rfl, Nat.zero_le _⟩
      iright; ileft
      iframe He
      ipureintro; trivial
  · wp_bind (App (Val #(methods cii.ty go!"Read" cii.v)) (Val #p))
    iapply HR $$ %ed %R %p %xs [HP Hp]
    · iframe HP Hp
      ipureintro; exact hpos
    iintro !> %n %err H
    wp_auto
    iapply HΦ $$ H

end proof

end EtcdGrove
end Perennial
