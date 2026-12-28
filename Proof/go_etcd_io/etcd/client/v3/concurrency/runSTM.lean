/-
Proof of `Spec/go_etcd_io/etcd/client/v3/concurrency/runSTM.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.concurrency.runSTM
public import Perennial.Golang.Theory.Chan.Idioms.Bag
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.concurrency go_etcd_io.etcd.api.v3

instance runSTM_stmResponse_countable [GooseExts] : Pos.Countable stmResponse :=
  .ofInjective (fun r => Pos.Countable.encode (r.resp', r.err'))
    (by rintro ⟨a, b⟩ ⟨a', b'⟩ h; have h := Pos.encode_inj h; simp_all)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

theorem runSTM.wp_proof :
    runSTM.spec (GF := GF) (hG := hG) := by
  intro V lvl pfx p P apply Q lo Pre Post
  wp_start as ⟨#Hm, Hst, #Hap, #Hlo, HPre, #Hupd⟩
  ihave #Hm' := Hm
  iunfold stmMethods at Hm'
  icases Hm' with ⟨#HGet, #HPut, #HRev, #HDel, #HCommit, #HReset⟩
  ihave #Hap' := Hap
  iunfold applySpec at Hap'
  ihave #Hupd' := Hupd
  iunfold stmUpdate at Hupd'
  simp only [stmIface]
  wp_auto
  wp_apply chan.wp_make2 (V := stmResponse) $$ [] as %ch %γ ⟨#His, -, Hown⟩
  · ipureintro; decide
  imod start_bag (fun r : stmResponse => stmResult (GF := GF) pfx lvl lo Q Pre Post r.resp' r.err') _ ch γ
    trivial $$ His Hown with #Hch
  ipersist outc
  -- the goroutine calls the connection: its fresh thread token's level 0 (`wp_fork_level0`)
  wp_apply wp_fork_level0 $$ [Hst HPre s apply]
  · iintro Hlt
    wp_auto
    wp_apply wp_with_defer_recover as %defer %pnc defer pnc
    ihave IH : iprop(∃ o : stmResponse, "out" ∷ out_ptr ↦ o ∗ "Hst" ∷ stmStale V lvl pfx p ∗
        "HPre" ∷ Pre ∗ "Hlt" ∷ levelTok 0) $$ [out Hst HPre Hlt]
    · iexists _; simp only [named]; iframe
    wp_for IH
    (try rw [if_pos (decide_eq_true rfl)])
    (try wp_auto)
    wp_apply HReset $$ [$Hst] as Hst
    ihave #Happ := Hap' $$ %lvl %p %STMSt.empty Hm
    wp_apply Happ $$ [$Hst $Hlt] as %r ⟨Hlt, Hr⟩
    · ipureintro; exact Nat.zero_le _
    iunfold stmRet at Hr
    icases Hr with (⟨%err, %Hr, %st', Hst, %Herr⟩ | %Hab)
    rotate_left
    · -- the attempt aborted (`panic(stmError{err})`): the panic leaves the loop and reaches the
      -- `Catch`, whose deferred literal recovers it and sends `(nil, err)`
      obtain ⟨e, Hne, rfl⟩ := Hab
      unfold stmAbort
      wp_auto
      wp_for_post
      wp_apply wp_recoverPanic $$ [$pnc] as pnc
      wp_apply wp_bag_send (P := fun r : stmResponse => stmResult (GF := GF) pfx lvl lo Q Pre Post r.resp' r.err')
        $$ [$Hch]
      · unfold stmResult; ileft; ipureintro; exact Hne
      iframe Hlt
    subst Hr
    wp_auto
    cases err with
    | ok e =>
      wp_auto
      wp_for_post
      wp_apply wp_bag_send (P := fun r : stmResponse => stmResult (GF := GF) pfx lvl lo Q Pre Post r.resp' r.err')
        $$ [$Hch]
      · unfold stmResult; ileft; ipureintro; simp
      wp_apply wp_recoverPanic $$ [$pnc] as pnc
      iframe Hlt
    | nil =>
      wp_auto
      ihave #Hupd1 := Hupd' $$ %st' %(Herr rfl)
      wp_apply HCommit $$ %st' %lo %Pre %(Post st') [$Hst $Hlo $Hlt $HPre $Hupd1] as %r ⟨Hlt, Hr⟩
      iunfold stmRet at Hr
      icases Hr with (⟨%resp, %Hr, Hst, Hres⟩ | %Hab)
      rotate_left
      · -- the commit aborted: as above
        obtain ⟨e, Hne, rfl⟩ := Hab
        unfold stmAbort
        wp_auto
        wp_for_post
        wp_apply wp_recoverPanic $$ [$pnc] as pnc
        wp_apply wp_bag_send (P := fun r : stmResponse => stmResult (GF := GF) pfx lvl lo Q Pre Post r.resp' r.err')
          $$ [$Hch]
        · unfold stmResult; ileft; ipureintro; exact Hne
        iframe Hlt
      subst Hr
      wp_auto
      icases Hres with (⟨%Hnull, HPre⟩ | ⟨%Hnn, Hout⟩)
      · subst Hnull
        wp_auto
        wp_for_post
        iframe
        iexists _
        simp only [named]
        iframe
      · (try wp_auto)
        (try rw [decide_eq_false Hnn])
        (try wp_auto)
        wp_for_post
        wp_apply wp_bag_send (P := fun r : stmResponse => stmResult (GF := GF) pfx lvl lo Q Pre Post r.resp' r.err')
          $$ [$Hch Hout]
        · unfold stmResult
          iright
          isplitr
          · ipureintro; rfl
          iexists st'
          iframe Hout
          ipureintro; exact Herr rfl
        wp_apply wp_recoverPanic $$ [$pnc] as pnc
        iframe Hlt
  wp_apply wp_bag_receive (t := stmResponse.ty) γ ch
    (fun r : stmResponse => stmResult (GF := GF) pfx lvl lo Q Pre Post r.resp' r.err') $$ [$Hch] as %r Hr
  iapply HΦ
  iexact Hr

end proof

end concurrency
end EtcdGrove
end Perennial
