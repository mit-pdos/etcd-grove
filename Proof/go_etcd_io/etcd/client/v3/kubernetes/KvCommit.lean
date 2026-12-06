/-
Lean-first (no Rocq counterpart).

**A linkv transaction's `Commit` over a client of one KV** (k8s-dist K8-24): linkvtxn's
`txn_Commit_st.law` with the transaction's `*kv` a client of the KV `γ` sending a write at most once
(`client.isKv api γ false`) in place of the members' registrations and `txnWriteOnce`, and the update at
`γ` only; from `txn.Commit.spec` (as kvremote's `txn_Commit_dist_law_holds`, which also keeps
`kvErr` and the state's short values, `kvLogOk_vals`). A single-KV client view's
`Commit` law is it (`kv_txnLaws`, `View.lean`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.kubernetes.KvDefs
public import Spec.go_etcd_io.etcd.client.v3.txn__Commit
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Calls

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kubernetes

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open go_etcd_io.etcd.server.v3.etcdserver etcd_txnlin client

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions]

/-- See the file header. -/
abbrev txnCommitKv.law : Prop :=
  ∀ (tp api : Loc) (addrs : List GoString) (γ : KVNames)
      (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (b : TxnBuild)
      (Q : KVState → IProp GF) (cs : List (linkv.MCmp GoString GoString))
      (t e : List (linkv.MOp GoString GoString)) (hb : b.model = clientTxn cs t e)
      (hne : t ++ e ≠ []) (hsz : txnSizeOk (txnWireOf b.model)),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
        (txnObjAt tp addrs ci cd b ∗ txnKvIs tp api ∗ client.isKv api γ false ∗
          callUpd γ (.txn cs t e) Q) }}
        (App (Val (tp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.txn.ty @!! go!"Commit"))
          (Val #()))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
          ((⌜err = GoInterface.nil⌝ ∗ ∃ (m : TxnRespM) (σ : KVState), txnRespMsg resp m ∗
            callRes (.txn cs t e) Q σ ∗
            ⌜m.succeeded = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs
                (linkv.txnOf cs t e)).1 ∧
              client.opRespsRel false ((linkv.txnOf cs t e).branch m.succeeded)
                (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (linkv.txnOf cs t e)).2.2
                m.resps ∧
              m.hdr.revision = W64 ((if (linkv.MIn.txn cs t e).isWrite then
                (kvOpStep (opIn (.txn cs t e)) σ).rev else σ.rev : Nat) : Int) ∧
              kvRevFits σ.rev ∧ ∀ v ∈ σ.kvs, v.value.length ≤ etcdKeyMax⌝) ∨
            (⌜err ≠ GoInterface.nil⌝ ∗ kvErr err)) }}

theorem txnCommitKv_of (hCommit : txn.Commit.spec (GF := GF) (hG := hG)) :
    txnCommitKv.law (GF := GF) (hG := hG) := by
  intro tp api addrs γ ci cd b Q cs t e hb hne hsz
  iintro %Φ ⟨#Pc, Hlt, Hobj, #Hkt, #Hkv, Hau⟩ HΦ
  have hw : txnWireOf b.model = linkv.txnOf cs t e := by rw [hb, txnWireOf_clientTxn]
  have hp : TxnModel.plain b.model := by rw [hb]; exact clientTxn_plain cs t e
  have hin : txnModelIn (txnWireOf b.model) := by rw [hw]; exact txnModelIn_txnOf cs t e
  have hro := txnReadonly_txnOf cs t e
  have hser := txnSerializable_txnOf cs t e hne
  ihave #HkvW := client.isKv_W api γ none false $$ Hkv
  wp_apply (hCommit tp addrs api γ none false ci cd b Q) $$ [Hlt Hobj Hau]
    as %resp %err ⟨Hlt, Hout⟩
  · iframe Hlt Hobj
    iframe #
    isplitl []
    · ipureintro; exact txnCommitPre_of_plain _ hp hin
    isplitl []
    · ipureintro; exact fun _ => KVOp.inWO_none _
    isplitl [Hau]; rotate_left
    · ipureintro; exact hsz
    simp only [intuitionisticallyIf, Bool.false_eq_true, ↓reduceIte]
    unfold callUpd
    rw [hw]
    cases hwr : (linkv.MIn.txn cs t e).isWrite
    · simp only [hwr, Bool.not_false] at hro
      simp only [Bool.false_eq_true, ↓reduceIte]
      iright
      icases Hau with (%h | #h)
      · ileft; ipureintro; exact ⟨hro, h⟩
      · iright; ileft
        isplitl []
        · ipureintro; exact ⟨hro, hser⟩
        iunfold kvReadAu at h
        iunfold kvAu at h
        iexact h
    · simp only [hwr, Bool.not_true] at hro
      simp only [↓reduceIte]
      iright; iright; iright
      isplitl []
      · ipureintro
        exact ⟨hro, ⟨(linkv.txnPlain_txnOf cs t e).1, (linkv.txnPlain_txnOf cs t e).2⟩⟩
      iunfold kvOpAu1 at Hau
      iunfold kvAu1 at Hau
      iExactEq Hau; rfl
  iapply HΦ
  iframe Hlt
  rw [hw]
  icases Hout with (⟨%Herr, %m, %σ, #Hm, HQ, %Hs, -⟩ | ⟨%Herr, #Hke, -⟩)
  · ileft
    isplitl []
    · ipureintro; exact Herr
    obtain ⟨hok, hrel, hrev, hb', hlog, -⟩ := Hs
    iexists m, σ
    iframe Hm
    unfold callRes
    cases hwr : (linkv.MIn.txn cs t e).isWrite
    · simp only [hwr, Bool.not_false] at hro
      simp only [hro, hser, Bool.false_eq_true, ↓reduceIte] at hrev ⊢
      iframe HQ
      ipureintro; exact ⟨hok, hrel, hrev, hb', kvLogOk_vals hlog⟩
    · simp only [hwr, Bool.not_true] at hro
      simp only [hro, Bool.false_eq_true, ↓reduceIte] at hrev ⊢
      iframe HQ
      ipureintro
      refine ⟨hok, hrel, ?_, hb', kvLogOk_vals hlog⟩
      rw [hrev, kvOpStep_txnOf_eq]
      rfl
  · iright
    iframe Hke
    ipureintro; exact Herr.1

end laws

end kubernetes
end EtcdGrove
end Perennial
