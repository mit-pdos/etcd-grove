/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__kickLeasePrimary.lean` (lease timing S5
stage B, #90, 2026-12-06; the first slice, safety): a non-blocking send on the wake-up channel, which is
never closed (`srvLeaseConfInv`'s `kickStateOk`), so the send cannot panic. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__kickLeasePrimary

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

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

theorem EtcdServer.kickLeasePrimary.wp_proof :
    EtcdServer.kickLeasePrimary.spec (GF := GF) (hG := hG) := by
  intro s γk
  wp_start as #Hcf
  iunfold srvLeaseConfInv at Hcf
  icases Hcf with ⟨-, %kc, %γch, #Hkc, #Hch, #Hkinv⟩
  (try wp_auto)
  wp_if_destruct
  · (try wp_auto)
    iapply HΦ
    itrivial
  (try wp_auto)
  wp_apply_core chan.wp_select_nonblocking
  isplit
  · iapply BigAndL.bigAndL_cons.2
    isplit
    · simp only [chan.nonblockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, kc, γch, ()
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      isplitr
      · iexact Hch
      unfold nonblockingSendAu nonblockingSendAuInner
      isplit
      · iapply ncfupd_of_fupd
        iinv Hkinv with Hi Hclose
        iapply fupd_mask_intro Std.LawfulSet.empty_subset
        iintro Hmask
        inext
        icases Hi with ⟨%st, Hoc, %Hst⟩
        iexists st
        iframe Hoc
        cases st with
        | RcvPending =>
          dsimp only
          iintro Hoc
          imod Hmask with -
          imod Hclose $$ [Hoc] with -
          · inext; iexists .SndCommit (); iframe Hoc; ipureintro; trivial
          imodintro
          (try wp_auto)
          iapply HΦ
          itrivial
        | Buffered buff =>
          dsimp only
          iintro Hoc
          imod Hmask with -
          imod Hclose $$ [Hoc] with -
          · inext; iexists .Buffered (buff ++ [()]); iframe Hoc; ipureintro; trivial
          imodintro
          (try wp_auto)
          iapply HΦ
          itrivial
        | Closed d =>
          simp only [kickStateOk] at Hst
        | _ => dsimp only; itrivial
      · itrivial
    iapply BigAndL.bigAndL_nil.2
    itrivial
  · (try wp_auto)
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial
