/-
Proof of `Spec/go_etcd_io/etcd/client/v3/leasing/txnLeasing__Commit.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.leasing.txnLeasing__Commit
public import Spec.go_etcd_io.etcd.client.v3.leasing.txnLeasing__eval
public import Spec.go_etcd_io.etcd.client.v3.leasing.txnLeasing__serverTxn
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingCommitLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasing

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.leasing go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.leasing.Assumptions]

theorem txnLeasing.Commit.wp_proof (heval : txnLeasing.eval.spec (GF := GF) (hG := hG))
    (hsrv : txnLeasing.serverTxn.spec (GF := GF) (hG := hG)) :
    txnLeasing.Commit.spec (GF := GF) (hG := hG) := by
  intro txn lkv γ pfx ctx cs b lo I Q
  wp_start as ⟨Htxn, Htok, #Hcc, #Hlo, HR, %Hbnd⟩
  icases ownTxnLeasing_lkv txn lkv γ pfx ctx cs b $$ Htxn with ⟨Htxn, #Hlkv⟩
  iapply fupd_wp
  imod lkv_borrow lkv γ pfx $$ [Hlkv Htok] with ⟨Hrd, Hloan, Hlt, Hrest⟩
  · iframe #; iframe
  imodintro
  iapply wp_fupd
  wp_auto_lc 1
  wp_apply heval $$ [$Htxn $Hrd] as %resp %err ⟨Htxn, Hrd, Hres⟩
  · ipureintro; exact Hbnd.1
  icases Hres with (%Hn | ⟨%Hn, Hev⟩)
  · subst Hn
    cases err with
    | nil =>
      wp_auto
      wp_apply hsrv $$ [$Hlt $Htxn $Hrd $Hcc $Hlo $HR] as %resp %err ⟨Hlt, Hrd, %tops, %eops, %Hops, Hres⟩
      · ipureintro; exact Hbnd.2
      imod lkv_giveBack lkv γ pfx $$ [Hlkv Hloan Hrd Hlt Hrest] with Htok
      · iframe #; iframe
      imodintro
      iapply HΦ
      iframe
      unfold commitOutcome
      iright
      iexists tops, eops
      iframe
      ipureintro; exact Hops
    | ok e =>
      wp_auto
      ihave %Hops := ownTxnLeasing_ops $$ Htxn
      obtain ⟨tops, eops, h1, h2⟩ := Hops
      imod lkv_giveBack lkv γ pfx $$ [Hlkv Hloan Hrd Hlt Hrest] with Htok
      · iframe #; iframe
      imodintro
      iapply HΦ
      iframe
      unfold commitOutcome
      iright
      iexists tops, eops
      isplitr
      · ipureintro; exact ⟨h1, h2⟩
      unfold txnCommitResultWith
      ileft; ipureintro; simp
  · obtain ⟨Hn, rfl⟩ := Hn
    simp only [Hn, decide_false]
    wp_auto
    imod lkv_giveBack lkv γ pfx $$ [Hlkv Hloan Hrd Hlt Hrest] with Htok
    · iframe #; iframe
    imodintro
    iapply HΦ
    iframe
    unfold commitOutcome
    ileft
    iunfold commitRight at HR
    icases HR with ⟨%R, -, HI, -⟩
    iframe
    ipureintro; exact ⟨rfl, Hn⟩

end proof

end leasing
end EtcdGrove
end Perennial
