/- Lean-first (no Rocq counterpart).

# A new client of the cluster runs STMs on an owned prefix (#102 item 13, 2026-12-24)

`isEtcdReadTxnKV_of_pfx`: the client's read transactions (gets alone, at the current revision or an earlier one) on an
owner's prefix of the shared KV answer from states of the shared history (`km_readTxn`): a linearizable one from the
current state, a serializable one from a state the KV has been in.

`isEtcdSTMClient_of_new`: so a client `New` returned for endpoints of the cluster meets what `clientv3/concurrency`'s STM
asks of one (`isEtcdSTMClient`), its callers seeing the prefix's current key-values through their owner's half
(`kvPfxView`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVPfxTxnLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.go_etcd_io.etcd.client.v3.KMReadTxn
public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvSTM
public import Proof.context.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver concurrency client

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- A read transaction asks for a linearizable read if one of its gets does (or it has none). -/
theorem readTxn_lin (os : List OpFull) (h : os.any (fun o => !o.base.serializable) = true) :
    (readTxn os).linearizable = true := by
  obtain ⟨o, ho, hs⟩ := List.any_eq_true.1 h
  unfold TxnModel.linearizable readTxn
  rw [Bool.or_eq_true]
  refine Or.inr (List.any_eq_true.2 ⟨.get o, ?_, ?_⟩)
  · rw [List.append_nil]; exact List.mem_map_of_mem ho
  · simpa [TxnOp.linearizable] using hs

section raft
variable [go_etcd_io.raft.v3.Assumptions]

/-- **`Commit()` of a read transaction**, for a client of the cluster, on an owner's prefix of the shared KV. -/
theorem kvPfx_readTxn_commit [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api tp : Loc)
    (addr : List GoString) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (γr : ServerRaftNames)
    (γk : KVNames) (p : GoString) (γ γh : GName) (okp : mvcc.Change → Prop) (σ₀ : KVState) (h0 : KVFresh σ₀)
    (hlog0 : 1 < γk.log0.length) (b : TxnBuild) (os : List OpFull) (hb : b.model = readTxn os) (lo : w64)
    (hop : ∀ o ∈ os, readOpOk p o) (hsz : txnSizeOk (readTxn os)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ txnObjAt tp addr ci cd b ∗
        txnKvIs tp api ∗ isKv api γk false ∗ kvInv γr γk ∗
        kvPfxH (Gg := hG.goose_globalGS) γk p γ okp γh σ₀ ∗
        etcdReached (EM := etcdModelOfKV (pfxNames γk γh)) lo }}
      (App (Val #(methods (txnIfaceOf tp).ty go!"Commit" (txnIfaceOf tp).v)) (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
        readTxnResult (EM := etcdModelOfKV (pfxNames γk γh)) p lo os resp err }} := by
  iintro %Φ ⟨#Pc, Hlt, Hobj, #Hkp, #Hkv, #Hinv, #Hpfx, #Hlo⟩ HΦ
  have hp : client.TxnModel.plain (readTxn os) := by
    refine ⟨fun op ho => ?_, fun op ho => by cases ho⟩
    obtain ⟨o, -, rfl⟩ := List.mem_map.1 ho
    trivial
  have hro := readTxn_readonly os
  have hser := txnServedLocally_wire (readTxn os)
  imod km_reached_lb (pfxNames γk γh) lo $$ Hlo with ⟨%lf, #Hlf, %Hll⟩
  ihave #HkvW := client.isKv_W api γk none false $$ Hkv
  let Q : KVState → IProp GF := if (readTxn os).linearizable then kvPfxReadQ γh σ₀ lf else fun _ => iprop(True)
  iapply wp_fupd
  iapply (v3.txn.wp_Commit tp addr api γk none false ci cd b Q) $$ [Hlt Hobj]
  · rw [hb]
    iframe Pc Hlt Hobj Hkp HkvW
    isplitl []
    · ipureintro; exact txnWireDepthOk_of_plain _ hp
    isplitl []
    · ipureintro; exact fun _ => KVOp.inWO_none _
    isplitl []; rotate_left
    · ipureintro; exact txnSizeOk_wireOf hsz
    simp only [intuitionisticallyIf]
    iright
    cases hlin : (readTxn os).linearizable
    · ileft; ipureintro; exact ⟨hro, by simp only [Q, hlin, Bool.false_eq_true, ↓reduceIte]⟩
    · iright; ileft
      isplitl []
      · ipureintro; exact ⟨hro, by rw [hser, hlin]; rfl⟩
      ihave #Hau := kvPfx_seenAu γk p γ γh okp σ₀ lf $$ [$Hpfx $Hlf]
      iunfold kvReadAu at Hau
      iunfold kvAu at Hau
      simp only [Q, hlin, ↓reduceIte]
      iexact Hau
  rw [hb]
  simp only [hro, hser, ↓reduceIte]
  inext
  iintro %resp %err ⟨Hlt, Hout⟩
  icases Hout with (⟨%Herr, %m, %σ, #Hm, #HQ, %Hs, -⟩ | ⟨%Herr, -⟩); rotate_left
  · imodintro
    iapply HΦ
    iframe Hlt
    unfold readTxnResult
    ileft; ipureintro; exact Herr.1
  obtain ⟨hsucc, hrel, hrev, h63, hok, -⟩ := Hs
  subst Herr
  ihave Hseen : iprop(|={⊤}=> monoListLbOwn γh σ.changes ∗
      ⌜1 ≤ σ.rev ∧ ((readTxn os).linearizable = true → sint.Z lo ≤ (σ.rev : Int))⌝) $$ []
  · cases hlin : (readTxn os).linearizable
    · simp only [Bool.not_false, ↓reduceIte]
      ihave %Hpos := kvPast_rev_pos γk hlog0 σ $$ HQ
      imod kvPfx_past γk p γ okp γh σ₀ γr σ $$ Hpfx Hinv HQ with #Hlb
      imodintro
      iframe Hlb
      ipureintro; exact ⟨Hpos, fun h => by cases h⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Q, hlin]
      iunfold kvPfxReadQ at HQ
      icases HQ with ⟨#Hlb, %Hpre⟩
      imodintro
      iframe Hlb
      ipureintro
      have h1 := h0.rev_eq Hpre.2
      have h5 := Hpre.1.length_le
      exact ⟨h0.rev_pos Hpre.2, fun _ => by omega⟩
  imod Hseen with ⟨#Hlb, %Hseen⟩
  imodintro
  iapply HΦ
  iframe Hlt
  iapply km_readTxn (pfxNames γk γh) lo p os resp m σ hop hok Hseen.1 h63
    (fun h => Hseen.2 (readTxn_lin os h)) hsucc hrel hrev $$ [$Hm $Hlb]

/-- **The read transactions of a client of the cluster** (see the file header). -/
theorem isEtcdReadTxnKV_of_pfx [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api : Loc)
    (γr : ServerRaftNames) (γk : KVNames) (p : GoString) (γ γh : GName) (okp : mvcc.Change → Prop) (σ₀ : KVState)
    (h0 : KVFresh σ₀) (hlog0 : 1 < γk.log0.length) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isKv api γk false ∗ kvInv γr γk ∗
      kvPfxH (Gg := hG.goose_globalGS) γk p γ okp γh σ₀ ∗ ctxErrClientAll ⊢
    isEtcdReadTxnKV (EM := etcdModelOfKV (pfxNames γk γh)) (kvIfaceOf api) p := by
  iintro ⟨#Pc, #Hkv, #Hinv, #Hpfx, #Hce⟩
  ihave ⟨%addr, #Hko⟩ := isKv_kvObjAt api γk false $$ Hkv
  unfold isEtcdReadTxnKV
  iintro !> %ci %cd %Φ !> ⟨#Hctx, #Hmd⟩ HΦ
  iunfold ctxErrClientAll at Hce
  ihave #Hcerr := Hce $$ %ci %cd Hctx
  iapply (v3.kv.wp_Txn api addr ci cd) $$ []
  · iframe Pc Hko Hcerr
    unfold ctxOk
    iframe Hmd
    ileft; iexact Hctx
  inext
  iintro %t ⟨%tp, %Ht, Hobj, #Htk⟩
  subst Ht
  iapply HΦ $$ %(txnIfaceOf tp)
  iexists (fun o => match o with
    | none => txnObjAt tp addr ci cd TxnBuild.empty
    | some os => iprop(txnObjAt tp addr ci cd ⟨readTxn os, false, true, false⟩ ∗
        ⌜∀ o ∈ os, readOpOk p o⌝))
  iframe Hobj
  unfold readTxnBuilderSpec
  isplitl []
  · iintro !> %sl %os %Ψ !> ⟨Hb, #Hos, %hop⟩ HΨ
    iapply (txn.Then.spec_gets v3.txn.wp_Then tp addr ci cd TxnBuild.empty sl os) $$ [Hb]
    · iframe Pc Hb Hos
      ipureintro; exact ⟨fun o ho => (hop o ho).1, rfl, rfl⟩
    inext
    iintro Hb
    iapply HΨ
    have hb : ({ TxnBuild.empty with
        model := { TxnBuild.empty.model with thenOps := TxnBuild.empty.model.thenOps ++ os.map TxnOp.get },
        cthen := true } : TxnBuild) = ⟨readTxn os, false, true, false⟩ := by
      simp only [TxnBuild.empty, TxnModel.empty, List.nil_append, readTxn]
    rw [hb]
    isplitl
    · iexact Hb
    · ipureintro; exact hop
  iintro !> %os %lo %Ψ !> ⟨Hlt, ⟨Hb, %hop⟩, #Hlo, %hsz⟩ HΨ
  iapply (kvPfx_readTxn_commit api tp addr ci cd γr γk p γ γh okp σ₀ h0 hlog0
    ⟨readTxn os, false, true, false⟩ os rfl lo hop hsz)
    $$ [Hlt Hb] HΨ
  iframe Pc Hlt Hb Htk Hkv Hinv Hpfx Hlo

end raft

variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [api_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **A client `New` returned for endpoints of the cluster runs STMs on an owned prefix** (see the file header; the
callers' updates run at `(kvPfxView γ Γ.kv.lm).mask`, `kvPfxView_mask`). -/
theorem isEtcdSTMClient_of_new [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [π : NetProtoGS]
    (cl : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) (γr : ServerRaftNames)
    (p : GoString) (γ γh : GName) (σ₀ : KVState) (hauth : Γ.auth = false) (h0 : KVFresh σ₀)
    (hlog0 : 1 < Γ.kv.log0.length)
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isNewClient cl eps V ∗ clientNoProxy cl ∗ membersAt (Gg := hG.goose_globalGS) eps Γ ∗ kvInv γr Γ.kv ∗
      kvPfxH (Gg := hG.goose_globalGS) Γ.kv p γ (fun _ => True) γh σ₀ ⊢
    isEtcdSTMClient (EM := etcdModelOfKV (pfxNames Γ.kv γh)) (kvPfxView γ Γ.kv.lm) cl p := by
  iintro ⟨#Pc, #Hcl, #Hnp, #Hms, #Hinv, #Hpfx⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hce : ctxErrClientAll (GF := GF) $$ []
  · rw [show ctxErrClientAll (GF := GF) = ctxErrClientAllW by rfl]
    iapply client.ctxErrClientAllW_of context.wp_ErrAny hAs $$ Pctx
  ihave ⟨%api, #Hkv⟩ := kvClient_of_new cl eps V Γ $$ [$Hcl $Hnp $Hms]
  ihave #Hs := isKv_of_kvClientAt cl api eps V Γ hauth $$ Hkv
  ihave #Hl := isKvL_of_kvClientAt cl api eps V Γ hauth $$ Hkv
  ihave ⟨%cx, %cd, #Hf, #Hctx, #Hmd⟩ := isNewClient_context cl eps V $$ Hcl
  iunfold kvClientAt at Hkv
  icases Hkv with ⟨-, -, #HKV, -⟩
  ihave #HT := isEtcdTxnKVU_of_pfx api γr Γ.kv p γ γh σ₀ h0 hlog0 $$ [$Pc $Hs $Hl $Hinv $Hpfx $Hce]
  ihave #HR := isEtcdReadTxnKV_of_pfx api γr Γ.kv p γ γh (fun _ => True) σ₀ h0 hlog0 $$ [$Pc $Hs $Hinv $Hpfx $Hce]
  unfold isEtcdSTMClient
  iexists kvIfaceOf api, cx, cd
  iframe HKV HT HR Hf Hctx Hmd

end wps

end etcd_dist
end EtcdGrove
end Perennial
