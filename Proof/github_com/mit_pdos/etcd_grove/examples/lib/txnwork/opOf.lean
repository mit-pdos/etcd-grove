/-
Lean-first (no Rocq counterpart).

The proof of `opOf`: by induction on the nesting (`msr`, as `opTL`'s recursion): a put, a delete or
a range is the client's constructor with the operation's options (`OpPut`, `OpDelete`; `OpGet`
over options needing the resource `rangeOpts` returns, `OpGet.wp_proofRes`); a nested transaction is
`OpTxn` of its node's comparisons (`cmpsFor`) and branches (`opsOf`'s loop, `opsOf_loop`, with the
induction hypothesis at the node's place).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.OpsOfLoop
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.putOpts
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.delOpts
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.rangeOpts
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.nodeTx
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpsFor
public import Spec.go_etcd_io.etcd.client.v3.OpPut
public import Spec.go_etcd_io.etcd.client.v3.OpDelete
public import Spec.go_etcd_io.etcd.client.v3.OpTxn
public import Proof.go_etcd_io.etcd.client.v3.OpGetRes

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem opOf.wp_proof (wp_putOpts : putOpts.spec (GF := GF) (hG := hG))
    (wp_delOpts : delOpts.spec (GF := GF) (hG := hG))
    (wp_rangeOpts : rangeOpts.spec (GF := GF) (hG := hG))
    (wp_nodeTx : nodeTx.spec (GF := GF) (hG := hG))
    (wp_cmpsFor : cmpsFor.spec (GF := GF) (hG := hG))
    (wp_OpPut : EtcdGrove.OpPut.spec (GF := GF) (hG := hG))
    (wp_OpDelete : EtcdGrove.OpDelete.spec (GF := GF) (hG := hG))
    (wp_NewOp : EtcdGrove.NewOp.spec (GF := GF) (hG := hG))
    (wp_OpTxn : EtcdGrove.OpTxn.spec (GF := GF) (hG := hG)) :
    opOf.spec (GF := GF) (hG := hG) := by
  intro x m fr op
  induction hn : msr m (sint.Z fr) true using Nat.strongRecOn generalizing fr op with
  | _ n IH =>
  wp_start as ⟨#Hin, %Hfr⟩
  wp_auto
  wp_if_destruct
  · wp_apply wp_putOpts $$ [] as %sl Hsl
    · iframe #
    imod optsOwn_persist _ _ $$ Hsl with #Hsl
    wp_apply wp_OpPut $$ [] as %o #Ho
    · iframe #; ipureintro; exact putOptsM_ok _ _ _
    (try wp_auto)
    iapply HΦ
    rw [opTL_put m _ op (by assumption)]
    iapply (opTAtC_leaf (GF := GF) o _).2
    isplit
    · iexact Ho
    ipureintro; rw [putModel_t]; decide
  wp_if_destruct
  · wp_apply wp_delOpts $$ [] as %sl Hsl
    · iframe #
    imod optsOwn_persist _ _ $$ Hsl with #Hsl
    wp_apply wp_OpDelete $$ [] as %o #Ho
    · iframe #; ipureintro; exact delOptsM_ok _ _
    (try wp_auto)
    iapply HΦ
    rw [opTL_del m _ op (by assumption)]
    iapply (opTAtC_leaf (GF := GF) o _).2
    isplit
    · iexact Ho
    ipureintro; rw [delModel_t]; decide
  wp_if_destruct
  · wp_apply wp_rangeOpts $$ [] as %sl ⟨%R, HR, #Hsl⟩
    · iframe #
    wp_apply (OpGet.wp_proofRes wp_NewOp op.Key' sl (rangeOptsM op.End' op.Opt') R) $$ [$HR] as %o ⟨#Ho, -⟩
    · iframe #; ipureintro; exact rangeOptsM_ok _ _
    (try wp_auto)
    iapply HΦ
    rw [opTL_get m _ op (by assumption)]
    iapply (opTAtC_leaf (GF := GF) o _).2
    isplit
    · iexact Ho
    ipureintro; rw [getModel_t]; decide
  wp_apply wp_nodeTx $$ [] as %t Ht
  · iframe #; ipureintro; exact Hfr
  iunfold txOwn at Ht
  icases Ht with ⟨#Hcm, #Hth, #He, %Hidx⟩
  have hlt : ∀ l : List TOp, (l = (nodeTxL m (sint.Z fr) (sint.Z op.Sub')).thn ∨
      l = (nodeTxL m (sint.Z fr) (sint.Z op.Sub')).els) → ∀ y ∈ l,
      msr m (sint.Z t.idx') true < n := by
    intro l hl y hy
    rw [Hidx.1, ← hn]
    apply msr_nodeTx
    intro _
    rcases hl with rfl | rfl
    · exact Or.inl (List.ne_nil_of_mem hy)
    · exact Or.inr (List.ne_nil_of_mem hy)
  (try wp_auto)
  wp_apply wp_cmpsFor $$ [] as %csl #Hcs
  · iframe #
  wp_apply (opsOf_loop x m t.idx' t.then' _
      (fun y hy => IH _ (hlt _ (Or.inl rfl) y hy) t.idx' y rfl)) $$ [] as %tsl #Hts
  · iframe #; ipureintro; word
  wp_apply (opsOf_loop x m t.idx' t.els' _
      (fun y hy => IH _ (hlt _ (Or.inr rfl) y hy) t.idx' y rfl)) $$ [] as %esl #Hes
  · iframe #; ipureintro; word
  wp_apply wp_OpTxn $$ [] as %o ⟨#Hf, #Hc, %Hs⟩
  · iframe #
  (try wp_auto)
  iapply HΦ
  rw [opTL_txn m _ op (by assumption) (by assumption) (by assumption), ← Hidx.1]
  iapply opTAtC_opTxn o _ tsl esl _ _ Hs
  iframe #
