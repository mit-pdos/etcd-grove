/- Both recipe transactions write conditionally. Retain kvErr on a failure
so the caller can compare it to ErrKeyExists with errors.Is. -/
module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueOps
public import Proof.go_etcd_io.etcd.client.v3.KMTxn

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver

theorem queueWrite_plain (l : w64) (t : TxnModel) (h : queueWrite l t) :
    client.TxnModel.plain t := by
  cases h <;> simp [client.TxnModel.plain, newKeyTxn, deleteRevTxn, client.TxnOp.plain]

theorem queueWrite_free (t : TxnModel) (h : queueWrite (W64 0) t) :
    client.TxnModel.kmFree t := by
  cases h <;> simp [client.TxnModel.kmFree, newKeyTxn, deleteRevTxn, client.TxnOp.kmFree]

theorem queueWrite_leased (l : w64) (t : TxnModel) (h : queueWrite l t) :
    txn.txnReadonly (txnWireOf t) = false ∧ txnPlainL (txnWireOf t) := by
  cases h <;> simp [txnPlainL, txn.txnLeased, txn.txnNoKeep, txn.opsLeased, txn.opsNoKeep,
    txn.opLeased, txn.opNoKeep, txn.txnReadonly, txn.opIsGet, txnWireOf, opWire,
    newKeyTxn, deleteRevTxn]

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions] [HasExt reflectExt]

/-- The writing branch of kv_txn_commit_km_mode with the full error retained. -/
theorem queue_commit_km [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (api tp : Loc) (addr : List GoString) (γ : KMNames) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (b : TxnBuild) (lo : w64) (pfx : GoString)
    (hp : TxnModel.plain b.model) (hu : b.model.Under pfx) (hx : ∀ o : OpFull,
      TxnOp.get o ∈ b.model.thenOps ++ b.model.elseOps → o.base.rev = W64 0 ∧ o.getExact)
    (hsz : txnSizeOk b.model)
    (hkeep : txn.txnReadonly (txnWireOf b.model) = false → ∀ σ : KVState,
      γ.W σ.changes → γ.W (kvOpStep (.txn (txnWireOf b.model)) σ).changes) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ txnObjAt tp addr ci cd b ∗
        txnKvIs tp api ∗ isKv api γ.kv false ∗ kmInv γ ∗ kmReachedAt γ (W64 1) ∗
        etcdReached (EM := etcdModelOfKV γ) lo ∗ (⌜txn.txnReadonly (txnWireOf b.model) = false⌝ ∗
        (⌜txn.txnPlainK (txnWireOf b.model)⌝ ∨
          (⌜γ.kv.lm = .revocable ∧ txnPlainL (txnWireOf b.model)⌝ ∗ isKvL api γ.kv none false))) }}
      (App (Val #(methods (txnIfaceOf tp).ty go!"Commit" (txnIfaceOf tp).v)) (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (
        txnCommitResultTok (EM := etcdModelOfKV γ) pfx lo b.model resp err ∗
        (⌜err = GoInterface.nil⌝ ∨ kvErr err)) }} := by
  iintro %Φ ⟨#Pc, Hlt, Hobj, #Hkp, #Hkv, #Hinv, #H1, #Hlo, Hmode⟩ HΦ
  -- the floor: changes the client saw, `lo` of them or more, and at least one
  imod km_reached_lb γ lo $$ Hlo with ⟨%l0, #Hl0, %Hll⟩
  iunfold kmReachedAt at H1
  icases H1 with ⟨%l1, #Hl1, %Hl1⟩
  ihave %Hc := mono_list_lb_valid γ.ch l0 l1 $$ Hl0 Hl1
  obtain ⟨lf, p0, p1, hlf⟩ := prefix_longer Hc
  ihave #Hlf : monoListLbOwn γ.ch lf $$ []
  · rcases hlf with rfl | rfl
    · iexact Hl0
    · iexact Hl1
  have hz1 : sint.Z (W64 1) = 1 := by word
  have hl0 := p0.length_le
  have hl1 := p1.length_le
  icases Hmode with ⟨%hro, #Hw⟩
  ihave Hau := km_write_au γ lf (.txn (txnWireOf b.model)) (hkeep hro) $$ [$Hinv $Hlf]
  ihave #HkvW := client.isKv_W api γ.kv none false $$ Hkv
  iapply (client.v3.txn.wp_Commit tp addr api γ.kv none false ci cd b
    (kmWriteQ γ lf (.txn (txnWireOf b.model)))) $$ [Hlt Hobj Hau]
  · iframe
    iframe #
    isplitl []
    · ipureintro; exact txnWireDepthOk_of_plain _ hp
    isplitl []
    · ipureintro; exact fun _ => KVOp.inWO_none _
    isplitl [Hau]; rotate_left
    · ipureintro; exact txnSizeOk_wireOf hsz
    simp only [intuitionisticallyIf]
    iright; iright; iright
    iunfold kvOpAu1 at Hau
    iunfold kvAu1 at Hau
    icases Hw with (%Hk | ⟨%Hl, #Hwide⟩)
    · ileft
      iframe Hau
      ipureintro; exact ⟨hro, Hk⟩
    · iright
      iframe Hau Hwide
      ipureintro; exact ⟨hro, Hl⟩
  simp only [hro, ↓reduceIte, Bool.false_eq_true]
  inext
  iintro %resp %err ⟨Hlt, Hout⟩
  iapply HΦ
  iframe Hlt
  icases Hout with (⟨%Herr, %m, %σ, #Hm, HQ, %Hs, -⟩ | ⟨%Herr, #Hke, -⟩)
  · subst Herr
    iunfold kmWriteQ at HQ
    icases HQ with ⟨#Hlb2, #Hlb, %Hpre, Htok⟩
    obtain ⟨hsucc, hrel, hrev, h63, hok, hok2, hnr, hlease, -⟩ := Hs
    have hrel := hrel.run fun _ => txnModelIn_wire_of_gets _ hx
    have hok2 := hok2 trivial
    have hstep := kvOpStep_txn_success σ (txnWireOf b.model) m.succeeded hro hsucc hnr (hlease trivial)
    rw [srvRunTxn_km σ _ hp hok] at hsucc hrel hrev hstep hok2
    have hrc := kvLogOk_rev σ hok
    have hlen := (kvLogOk_log hok).2.2.2
    have hlp := Hpre.length_le
    have hg := fun o ho => (hx o ho).2
    isplitl
    · by_cases hcs : (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log)
          b.model).2.1 = []
      · rw [hcs, KVState.commit_nil] at hrev
        iclear Htok Hlb2
        iapply (km_result_nowrite γ lo pfx b.model resp m σ hp hu
          hg hok (by omega) h63 (fun _ => by omega)
          hcs hsucc hrel hrev) $$ [$Hm $Hlb]
      · rw [KVState.commit_rev σ _ hcs, ← hlen] at hrev
        rw [← hstep] at hok2
        iapply (km_result_wrote γ lo pfx b.model resp m σ _ hp hu hg hok h63 (by omega)
          hcs hstep hok2 hsucc hrel hrev) $$ [$Hm $Hlb $Hlb2 $Htok]
    · ileft; ipureintro; rfl
  · isplitl []
    · unfold txnCommitResultTok; ileft; ipureintro; exact Herr.1
    · iright; iexact Hke

/-- A transaction on the client's own KV field, at context.TODO().
Only leased creations require a revocable server. -/
theorem queueTxn_of_km [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (api : Loc) (γ : KMNames) (pfx : GoString) (lease : w64)
    (hl : lease ≠ W64 0 → γ.kv.lm = .revocable)
    (hkeep : ∀ t, queueWrite lease t → ∀ σ : KVState,
      γ.W σ.changes → γ.W (kvOpStep (.txn (txnWireOf t)) σ).changes) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isKv api γ.kv false ∗
      isKvL api γ.kv none false ∗ kmInv γ ∗ kmReachedAt γ (W64 1) ⊢
      queueTxn (EM := etcdModelOfKV γ) (kvIfaceOf api) pfx lease := by
  have hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty :=
    Or.inr (by go_type_set)
  iintro ⟨#Pc, #Hkv, #Hwide, #Hinv, #H1⟩
  ihave ⟨%addr, #Hko⟩ := isKv_kvObjAt api γ.kv false $$ Hkv
  unfold queueTxn
  iintro !> %Φ !> - HΦ
  imod (todo_ctx (GF := GF) hAs) with ⟨%cd, #Hctx, #Hce⟩
  iapply (client.v3.kv.wp_Txn api addr todoCtxVal cd) $$ []
  · iframe #
  inext
  iintro %t ⟨%tp, %Ht, Hobj, #Htk⟩
  subst Ht
  iapply HΦ $$ %(txnIfaceOf tp)
  iexists (txnObjAt tp addr todoCtxVal cd)
  iframe Hobj
  unfold queueBuilder
  isplitl []
  · iintro !> %b %sl %ms %Ψ !> ⟨Hb, Hc, %hf⟩ HΨ
    iapply (client.v3.txn.wp_If tp addr todoCtxVal cd b sl ms) $$ [Hb Hc] HΨ
    iframe Pc Hb Hc
    ipureintro; exact hf
  isplitl []
  · iintro !> %b %sl %os %ops %Ψ !> ⟨Hb, Hos, %hf⟩ HΨ
    iapply (client.v3.txn.wp_Then_plain tp addr todoCtxVal cd b sl os ops) $$ [Hb Hos] HΨ
    iframe Pc Hb Hos
    ipureintro; exact hf
  iintro !> %b %lo %Ψ !> ⟨Hlt, Hb, #Hlo, %hu⟩ HΨ
  obtain ⟨hu, hx, hsz, ht⟩ := hu
  obtain ⟨hro, hL⟩ := queueWrite_leased _ _ ht
  have hp := queueWrite_plain _ _ ht
  iapply (queue_commit_km api tp addr γ todoCtxVal cd b lo pfx hp hu hx.1 hsz
    (fun _ => hkeep _ ht)) $$ [Hlt Hb] HΨ
  iframe Pc Hlt Hb Htk Hkv Hinv H1 Hlo
  isplitl []
  · ipureintro; exact hro
  by_cases hn : lease = W64 0
  · subst lease
    ileft
    ipureintro
    exact txn.txnPlainK_of_plain _ (txnPlain_wire _ hp hx (kmFree_leaseFree _ (queueWrite_free _ ht)))
  iright
  iframe Hwide
  ipureintro; exact ⟨hl hn, hL⟩

end Perennial.EtcdGrove.recipes
end
