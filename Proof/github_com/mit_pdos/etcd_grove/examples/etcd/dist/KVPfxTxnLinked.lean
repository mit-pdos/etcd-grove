/- Lean-first (no Rocq counterpart).

# The shared KV: a client's transactions, as a transaction library takes them (#102 item 13, 2026-12-24)

`isEtcdTxnKVU_of_pfx`: the `*kv` of a client of the cluster, with an owner's prefix `p` of the shared KV (`kvPfxH`), meets
`isEtcdTxnKVU` at the owner's view (`kvPfxView γ`) and the model of the shared history (`etcdModelOfKV (pfxNames γk γh)`):
`kv.Txn(ctx)` returns a builder whose `Commit()` runs its caller's update at the instant etcd runs the transaction
(`kvPfx_txnAu`, KVPfxTxn.lean). A read-only transaction runs no update: a linearizable one reads the current state, a
serializable one a state the KV has been in.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVPfxTxn
public import Proof.go_etcd_io.etcd.client.v3.KMTxn
public import Proof.go_etcd_io.etcd.client.v3.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver concurrency client

/-! ## The transactions a view's leases allow, on the wire -/

theorem plain_of_leaseIn {P : w64 → Prop} {t : TxnModel} (h : ∀ op ∈ t.thenOps ++ t.elseOps, op.LeaseIn P) :
    client.TxnModel.plain t := by
  have h1 : ∀ op : TxnOp, op.LeaseIn P → client.TxnOp.plain op := fun op h => by cases op <;> first | exact h.elim | trivial
  exact ⟨fun op ho => h1 op (h op (List.mem_append_left _ ho)), fun op ho => h1 op (h op (List.mem_append_right _ ho))⟩

theorem opsPlainK_wire_of (ops : List TxnOp) (hx : ∀ o : OpFull, TxnOp.get o ∈ ops → o.base.rev = W64 0)
    (h : ∀ op ∈ ops, op.LeaseIn (· = W64 0)) : txn.opsPlainK (ops.map opWire) := by
  induction ops with
  | nil => trivial
  | cons op ops ih =>
    refine ⟨?_, ih (fun o ho => hx o (List.mem_cons_of_mem _ ho)) fun o ho => h o (List.mem_cons_of_mem _ ho)⟩
    have h0 := h op List.mem_cons_self
    cases op with
    | get o =>
      simp only [opWire, txn.opPlainK]
      exact (wire_fields o).2.2.1.trans (hx o List.mem_cons_self)
    | put k v l => simp only [opWire, txn.opPlainK]; exact h0
    | putIgnVal k l => obtain ⟨l', rfl, rfl⟩ := h0; simp [opWire, txn.opPlainK]
    | putKeep k v => exact h0.elim
    | delete o => simp only [opWire, txn.opPlainK]
    | txn c t e => exact h0.elim

theorem opsLeased_wire_of {P : w64 → Prop} (ops : List TxnOp)
    (hx : ∀ o : OpFull, TxnOp.get o ∈ ops → o.base.rev = W64 0) (h : ∀ op ∈ ops, op.LeaseIn P) :
    txn.opsLeased (ops.map opWire) ∧ txn.opsNoKeep (ops.map opWire) := by
  induction ops with
  | nil => exact ⟨trivial, trivial⟩
  | cons op ops ih =>
    obtain ⟨i1, i2⟩ := ih (fun o ho => hx o (List.mem_cons_of_mem _ ho)) fun o ho => h o (List.mem_cons_of_mem _ ho)
    have h0 := h op List.mem_cons_self
    simp only [List.map_cons, txn.opsLeased, txn.opsNoKeep]
    refine ⟨⟨?_, i1⟩, ?_, i2⟩
    · cases op with
      | get o =>
        simp only [opWire, txn.opLeased]
        exact (wire_fields o).2.2.1.trans (hx o List.mem_cons_self)
      | txn c t e => exact h0.elim
      | _ => simp only [opWire, txn.opLeased]
    · cases op with
      | putIgnVal k l => obtain ⟨l', rfl, -⟩ := h0; simp [opWire, txn.opNoKeep]
      | putKeep k v => exact h0.elim
      | txn c t e => exact h0.elim
      | _ => simp only [opWire, txn.opNoKeep]

theorem TxnOp.LeaseIn.mono {P Q : w64 → Prop} (h : ∀ l, P l → Q l) (op : TxnOp) (ho : op.LeaseIn P) : op.LeaseIn Q := by
  cases op with
  | put k v l => exact h l ho
  | putIgnVal k l => obtain ⟨l', h1, h2⟩ := ho; exact ⟨l', h1, h l' h2⟩
  | _ => exact ho

/-- **A writing transaction whose leases the mode has** is one of the two that etcd's contract covers. -/
theorem commitMode_of_lease (lm : lease.Mode) (t : TxnModel)
    (hx : ∀ o : OpFull, TxnOp.get o ∈ t.thenOps ++ t.elseOps → o.base.rev = W64 0 ∧ o.getExact)
    (h : ∀ op ∈ t.thenOps ++ t.elseOps, op.LeaseIn (fun l => l = W64 0 ∨ lm = .revocable)) :
    txn.txnPlainK (txnWireOf t) ∨ (lm = .revocable ∧ txnPlainL (txnWireOf t)) := by
  by_cases hl : lm = .revocable
  · obtain ⟨a1, a2⟩ := opsLeased_wire_of t.thenOps (fun o ho => (hx o (List.mem_append_left _ ho)).1)
      fun op ho => h op (List.mem_append_left _ ho)
    obtain ⟨b1, b2⟩ := opsLeased_wire_of t.elseOps (fun o ho => (hx o (List.mem_append_right _ ho)).1)
      fun op ho => h op (List.mem_append_right _ ho)
    exact Or.inr ⟨hl, ⟨a1, b1⟩, a2, b2⟩
  · have h' : ∀ op ∈ t.thenOps ++ t.elseOps, op.LeaseIn (· = W64 0) := fun op ho =>
      TxnOp.LeaseIn.mono (fun l hl' => hl'.resolve_right hl) op (h op ho)
    exact Or.inl ⟨opsPlainK_wire_of _ (fun o ho => (hx o (List.mem_append_left _ ho)).1)
        fun op ho => h' op (List.mem_append_left _ ho),
      opsPlainK_wire_of _ (fun o ho => (hx o (List.mem_append_right _ ho)).1)
        fun op ho => h' op (List.mem_append_right _ ho)⟩

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.raft.v3.Assumptions]

/-- **`Commit()` with its caller's update**, for a client of the cluster that owns the prefix `p` of the shared KV. -/
theorem kvPfx_txn_commit [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api tp : Loc)
    (addr : List GoString) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (γr : ServerRaftNames)
    (γk : KVNames) (p : GoString) (γ γh : GName) (σ₀ : KVState) (h0 : KVFresh σ₀) (hlog0 : 1 < γk.log0.length)
    (b : TxnBuild) (lo : w64) (Pre : IProp GF) (Post : w64 → List EtcdKv → List EtcdKv → IProp GF)
    (hu : b.model.Under p) (hsz : txnSizeOk b.model)
    (hx : ∀ o : OpFull, TxnOp.get o ∈ b.model.thenOps ++ b.model.elseOps → o.base.rev = W64 0 ∧ o.getExact)
    (hls : ∀ op ∈ b.model.thenOps ++ b.model.elseOps, op.LeaseIn (kvPfxView (GF := GF) γ γk.lm).lease) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ txnObjAt tp addr ci cd b ∗
        txnKvIs tp api ∗ isKv api γk false ∗ isKvL api γk none false ∗ kvInv γr γk ∗
        kvPfxH (Gg := hG.goose_globalGS) γk p γ (fun _ => True) γh σ₀ ∗
        etcdReached (EM := etcdModelOfKV (pfxNames γk γh)) lo ∗ Pre ∗
        etcdUpdate (kvPfxView γ γk.lm) Pre (txnStep (EM := etcdModelOfKV (pfxNames γk γh)) p lo b.model) Post }}
      (App (Val #(methods (txnIfaceOf tp).ty go!"Commit" (txnIfaceOf tp).v)) (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
        txnCommitResultU (EM := etcdModelOfKV (pfxNames γk γh)) p lo b.model Pre Post resp err }} := by
  iintro %Φ ⟨#Pc, Hlt, Hobj, #Hkp, #Hkv, #Hwide, #Hinv, #Hpfx, #Hlo, HPre, #Hupd⟩ HΦ
  have hp := plain_of_leaseIn hls
  have hg := fun o ho => (hx o ho).2
  imod km_reached_lb (pfxNames γk γh) lo $$ Hlo with ⟨%lf, #Hlf, %Hll⟩
  have hser := txnServedLocally_wire b.model
  ihave #HkvW := client.isKv_W api γk none false $$ Hkv
  cases hro : txn.txnReadonly (txnWireOf b.model)
  · -- writing: the caller's update runs with the transaction
    have hmode := commitMode_of_lease γk.lm b.model hx hls
    ihave Hau := kvPfx_txnAu γk p γ γh σ₀ h0 γk.lm b.model hp hu lo lf Hll Pre Post $$ [HPre]
    · iframe Hpfx HPre Hupd
      iexact Hlf
    iapply (v3.txn.wp_Commit tp addr api γk none false ci cd b
      (kvPfxTxnQ p γh σ₀ b.model lf Pre Post)) $$ [Hlt Hobj Hau]
    · iframe Pc Hlt Hobj Hkp HkvW
      isplitl []
      · ipureintro; exact txnCommitPre_of_plain _ hp (txnModelIn_wire_of_gets _ hx)
      isplitl []
      · ipureintro; exact fun _ => KVOp.inWO_none _
      isplitl [Hau]; rotate_left
      · ipureintro; exact txnSizeOk_wireOf hsz
      simp only [intuitionisticallyIf]
      iright; iright; iright
      rcases hmode with hk | hl
      · ileft
        iframe Hau
        ipureintro; exact ⟨hro, hk⟩
      · iright
        iframe Hau Hwide
        ipureintro; exact ⟨hro, hl⟩
    simp only [hro, ↓reduceIte, Bool.false_eq_true]
    inext
    iintro %resp %err ⟨Hlt, Hout⟩
    iapply HΦ
    iframe Hlt
    unfold txnCommitResultU
    icases Hout with (⟨%Herr, %m, %σ, #Hm, HQ, %Hs, -⟩ | ⟨%Herr, -⟩)
    · iright
      isplitl []
      · ipureintro; exact Herr
      iunfold kvPfxTxnQ at HQ
      icases HQ with ⟨#Hlb, #Hlb2, %Hpre, HP⟩
      obtain ⟨hsucc, hrel, hrev, h63, hok, hok2, hnr, hlease, -⟩ := Hs
      have hok2 := hok2 trivial
      have hstep := kvOpStep_txn_success σ (txnWireOf b.model) m.succeeded hro hsucc hnr (hlease trivial)
      rw [srvRunTxn_km σ _ hp hok] at hsucc hrel hrev hstep hok2
      have hrc := kvLogOk_rev σ hok
      have hlen := (kvLogOk_log hok).2.2.2
      have hlp := Hpre.1.length_le
      have hpos : 1 ≤ σ.rev := by
        have h1 := h0.rev_eq Hpre.2
        have h2 := Hpre.2.2.2.length_le
        have h3 := h0.2.2
        have h4 : σ₀.rev = σ₀.changes.length := by rw [show σ₀.rev = σ₀.compacted + σ₀.changes.length from rfl, h0.1, Nat.zero_add]
        omega
      have hv : pfxView p σ = txn.underPfx p (mvcc.stateAfter σ.log) := by rw [← kvLogOk_kvs σ hok]; rfl
      by_cases hcs : (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) b.model).2.1 = []
      · rw [hcs, KVState.commit_nil] at hrev hstep
        ihave ⟨%hw, H⟩ := km_txnAt_nowrite (pfxNames γk γh) lo p b.model resp m σ hp hu hg hok hpos h63
          (fun _ => by omega) hcs hsucc hrel hrev $$ [$Hm $Hlb]
        rw [hstep]
        iunfold kmTxnAt at H
        icases H with ⟨H1, H2, %H3, H4⟩
        iexists _, _
        iframe H1 H2 H4
        isplitl []
        · ipureintro; exact H3
        simp only [hw, Bool.false_eq_true, ↓reduceIte]
        iexact HP
      · rw [KVState.commit_rev σ _ hcs, ← hlen] at hrev
        rw [← hstep] at hok2
        have hne : (kvOpStep (.txn (txnWireOf b.model)) σ).rev ≠ σ.rev := by
          rw [hstep, KVState.commit_rev σ _ hcs]; omega
        ihave ⟨%hw, H⟩ := km_txnAt_wrote (pfxNames γk γh) lo p b.model resp m σ _ hp hu hg hok h63 (by omega)
          hcs hstep hok2 hsucc hrel hrev $$ [$Hm $Hlb $Hlb2]
        iunfold kmTxnAt at H
        icases H with ⟨H1, H2, %H3, H4⟩
        iexists _, _
        iframe H1 H2 H4
        isplitl []
        · ipureintro; exact H3
        rw [ite_eq_right hne, hv, ← hlen]
        simp only [hw, ↓reduceIte]
        iexact HP
    · ileft; ipureintro; exact Herr.1
  · -- read-only: no update runs
    have hall := hro
    rw [txnReadonly_wire] at hall
    let Q : KVState → IProp GF := if b.model.linearizable then kvPfxReadQ γh σ₀ lf else fun _ => iprop(True)
    iapply wp_fupd
    iapply (v3.txn.wp_Commit tp addr api γk none false ci cd b Q) $$ [Hlt Hobj]
    · iframe Pc Hlt Hobj Hkp HkvW
      isplitl []
      · ipureintro; exact txnCommitPre_of_plain _ hp (txnModelIn_wire_of_gets _ hx)
      isplitl []
      · ipureintro; exact fun _ => KVOp.inWO_none _
      isplitl []; rotate_left
      · ipureintro; exact txnSizeOk_wireOf hsz
      simp only [intuitionisticallyIf]
      iright
      cases hlin : b.model.linearizable
      · ileft; ipureintro; exact ⟨hro, by simp only [Q, hlin, Bool.false_eq_true, ↓reduceIte]⟩
      · iright; ileft
        isplitl []
        · ipureintro; exact ⟨hro, by rw [hser, hlin]; rfl⟩
        ihave #Hau := kvPfx_seenAu γk p γ γh (fun _ => True) σ₀ lf $$ [$Hpfx $Hlf]
        iunfold kvReadAu at Hau
        iunfold kvAu at Hau
        simp only [Q, hlin, ↓reduceIte]
        iexact Hau
    simp only [hro, hser, ↓reduceIte]
    inext
    iintro %resp %err ⟨Hlt, Hout⟩
    unfold txnCommitResultU
    icases Hout with (⟨%Herr, %m, %σ, #Hm, #HQ, %Hs, -⟩ | ⟨%Herr, -⟩); rotate_left
    · imodintro
      iapply HΦ
      iframe Hlt
      ileft; ipureintro; exact Herr.1
    obtain ⟨hsucc, hrel, hrev, h63, hok, -⟩ := Hs
    rw [srvRunTxn_km σ _ hp hok] at hsucc hrel
    have hrc := kvLogOk_rev σ hok
    -- the state read is one of the shared history, at a positive revision
    ihave Hseen : iprop(|={⊤}=> monoListLbOwn γh σ.changes ∗
        ⌜1 ≤ σ.rev ∧ (b.model.linearizable = true → sint.Z lo ≤ (σ.rev : Int))⌝) $$ []
    · cases hlin : b.model.linearizable
      · simp only [Bool.not_false, ↓reduceIte]
        ihave %Hpos := kvPast_rev_pos γk hlog0 σ $$ HQ
        imod kvPfx_past γk p γ (fun _ => True) γh σ₀ γr σ $$ Hpfx Hinv HQ with #Hlb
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
        have h2 := Hpre.2.2.2.length_le
        have h3 := h0.2.2
        have h4 : σ₀.rev = σ₀.changes.length := by rw [show σ₀.rev = σ₀.compacted + σ₀.changes.length from rfl, h0.1, Nat.zero_add]
        have h5 := Hpre.1.length_le
        exact ⟨by omega, fun _ => by omega⟩
    imod Hseen with ⟨#Hlb, %Hseen⟩
    imodintro
    iapply HΦ
    iframe Hlt
    iright
    isplitl []
    · ipureintro; exact Herr
    ihave ⟨%hw, H⟩ := km_txnAt_nowrite (pfxNames γk γh) lo p b.model resp m σ hp hu hg hok Hseen.1 h63 Hseen.2
      (srvRunTxn_ro_nil _ _ _ hp hall) hsucc hrel hrev $$ [$Hm $Hlb]
    iunfold kmTxnAt at H
    icases H with ⟨H1, H2, %H3, H4⟩
    iexists _, _
    iframe H1 H2 H4
    isplitl []
    · ipureintro; exact H3
    simp only [hw, Bool.false_eq_true, ↓reduceIte]
    iexact HPre

/-- **The transactions of a client of the cluster, with their callers' updates** (see the file header). -/
theorem isEtcdTxnKVU_of_pfx [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api : Loc)
    (γr : ServerRaftNames) (γk : KVNames) (p : GoString) (γ γh : GName) (σ₀ : KVState) (h0 : KVFresh σ₀)
    (hlog0 : 1 < γk.log0.length) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isKv api γk false ∗ isKvL api γk none false ∗
      kvInv γr γk ∗ kvPfxH (Gg := hG.goose_globalGS) γk p γ (fun _ => True) γh σ₀ ∗ ctxErrClientAll ⊢
    isEtcdTxnKVU (EM := etcdModelOfKV (pfxNames γk γh)) (kvPfxView γ γk.lm) (kvIfaceOf api) p := by
  iintro ⟨#Pc, #Hkv, #Hwide, #Hinv, #Hpfx, #Hce⟩
  ihave ⟨%addr, #Hko⟩ := isKv_kvObjAt api γk false $$ Hkv
  unfold isEtcdTxnKVU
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
  iexists (txnObjAt tp addr ci cd)
  iframe Hobj
  unfold txnBuilderSpecU
  isplitl []
  · iintro !> %b %sl %ms %Ψ !> ⟨Hb, Hc, %hf⟩ HΨ
    iapply (v3.txn.wp_If tp addr ci cd b sl ms) $$ [Hb Hc] HΨ
    iframe Pc Hb Hc
    ipureintro; exact hf
  isplitl []
  · iintro !> %b %sl %os %ops %Ψ !> ⟨Hb, Hos, %hf⟩ HΨ
    iapply (v3.txn.wp_Then_plain tp addr ci cd b sl os ops) $$ [Hb Hos] HΨ
    iframe Pc Hb Hos
    ipureintro; exact hf
  isplitl []
  · iintro !> %b %sl %os %ops %Ψ !> ⟨Hb, Hos, %hf⟩ HΨ
    iapply (v3.txn.wp_Else_plain tp addr ci cd b sl os ops) $$ [Hb Hos] HΨ
    iframe Pc Hb Hos
    ipureintro; exact hf
  iintro !> %b %lo %Pre %Post %Ψ !> ⟨Hlt, Hb, #Hlo, %hu, %hls, HPre, #Hupd⟩ HΨ
  iapply (kvPfx_txn_commit api tp addr ci cd γr γk p γ γh σ₀ h0 hlog0 b lo Pre Post hu.1 hu.2.1 hu.2.2 hls)
    $$ [Hlt Hb HPre] HΨ
  iframe Pc Hlt Hb Htk Hkv Hwide Hinv Hpfx Hlo HPre Hupd

end wps

end etcd_dist
end EtcdGrove
end Perennial
