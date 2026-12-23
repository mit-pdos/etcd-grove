/-
The two ownership comparisons, the default Get, and Commit on a concrete
client transaction. The read's floor comes from the two waits, and the
adapter can restrict writes to the protected keys.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.FenceHistory
public import Proof.go_etcd_io.etcd.client.v3.KMTxn
public import Proof.fmt.SprintfPure

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.api.v3

def fenceIf (k₁ k₂ : GoString) (c₁ c₂ : w64) : TxnBuild :=
  { TxnBuild.empty with
    model := { TxnModel.empty with cmps := [createGuard k₁ c₁, createGuard k₂ c₂] }, cif := true }

def fenceBuild (k₁ k₂ : GoString) (c₁ c₂ : w64) : TxnBuild :=
  { model := fenceTxn k₁ k₂ c₁ c₂, cif := true, cthen := true, celse := false }

theorem fenceTxn_plain (k₁ k₂ : GoString) (c₁ c₂ : w64) :
    client.TxnModel.plain (fenceTxn k₁ k₂ c₁ c₂) := by
  simp [client.TxnModel.plain, fenceTxn, client.TxnOp.plain]

theorem fenceTxn_exactGets (k₁ k₂ : GoString) (c₁ c₂ : w64) :
    (fenceTxn k₁ k₂ c₁ c₂).exactGets := by
  simp [TxnModel.exactGets, fenceTxn, TxnOp.isGet]
  refine ⟨rfl, ?_⟩
  -- The key is absent from the options tested by getExact.
  change (keyOp []).getExact
  unfold OpFull.getExact
  decide

theorem fenceTxn_readonly (k₁ k₂ : GoString) (c₁ c₂ : w64) :
    txn.txnReadonly (txnWireOf (fenceTxn k₁ k₂ c₁ c₂)) = true := by
  rw [txnReadonly_wire]
  rfl

section client
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- Both Mutex.IsOwner and the election's explicit Compare give a createGuard. -/
theorem wp_fence_If (tp : Loc) (addr : List GoString) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (sl : GoSlice)
    (a b : go_etcd_io.etcd.client.v3.Cmp) (k₁ k₂ : GoString) (c₁ c₂ : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
        txnObjAt tp addr ci cd TxnBuild.empty ∗ sl ↦*□ [a, b] ∗
        cmpAt a (createGuard k₁ c₁) ∗ cmpAt b (createGuard k₂ c₂) }}
      (App (Val #(methods (txnIfaceOf tp).ty go!"If" (txnIfaceOf tp).v)) (Val #sl))
    {{ RET #(GoInterface.ok (txnIfaceOf tp)); txnObjAt tp addr ci cd (fenceIf k₁ k₂ c₁ c₂) }} := by
  iintro %Φ ⟨#Pc, Hobj, #Hsl, #Ha, #Hb⟩ HΦ
  iapply (v3.txn.wp_If tp addr ci cd TxnBuild.empty sl [createGuard k₁ c₁, createGuard k₂ c₂])
    $$ [Hobj]
  · iframe Pc Hobj
    isplitl
    · unfold cmpsAt
      iexists [a, b]
      iframe Hsl
      isplitr
      · ipureintro; rfl
      imodintro
      iintro %i %c %m %Hc %Hm
      rcases i with _ | _ | i
      · simp at Hc Hm; subst Hc Hm; iexact Ha
      · simp at Hc Hm; subst Hc Hm; iexact Hb
      · simp at Hc
    ipureintro; exact ⟨rfl, rfl, rfl⟩
  inext
  iintro Hobj
  iapply HΦ
  iapply (txnBuild_conv (txnObjAt tp addr ci cd) _ _ (by rfl)) $$ Hobj

/-- The default Get on the second key makes this a linearizable transaction. -/
theorem wp_fence_Then (tp : Loc) (addr : List GoString) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (sl : GoSlice)
    (o : go_etcd_io.etcd.client.v3.Op) (k₁ k₂ : GoString) (c₁ c₂ : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
        txnObjAt tp addr ci cd (fenceIf k₁ k₂ c₁ c₂) ∗ sl ↦*□ [o] ∗ opFullAt o (keyOp k₂) }}
      (App (Val #(methods (txnIfaceOf tp).ty go!"Then" (txnIfaceOf tp).v)) (Val #sl))
    {{ RET #(GoInterface.ok (txnIfaceOf tp)); txnObjAt tp addr ci cd (fenceBuild k₁ k₂ c₁ c₂) }} := by
  iintro %Φ ⟨#Pc, Hobj, #Hsl, #Ho⟩ HΦ
  iapply (v3.txn.wp_Then_plain tp addr ci cd (fenceIf k₁ k₂ c₁ c₂) sl
    [keyOp k₂] [.get (keyOp k₂)]) $$ [Hobj]
  · iframe Pc Hobj
    isplitl
    · unfold opsAt
      iexists [o]
      iframe Hsl
      isplitr
      · ipureintro; rfl
      imodintro
      iintro %i %v %m %Hv %Hm
      rcases i with _ | i
      · simp at Hv Hm; subst Hv Hm; iexact Ho
      · simp at Hv
    ipureintro
    exact ⟨by simp [keyOp_txnOpOf], rfl, rfl⟩
  inext
  iintro Hobj
  iapply HΦ
  iapply (txnBuild_conv (txnObjAt tp addr ci cd) _ _ (by rfl)) $$ Hobj

omit [go_etcd_io.etcd.client.v3.Assumptions] in
/-- A successful wait already witnesses a positive revision in a log seen
by the client. In particular the read needs no extra bootstrap premise. -/
theorem km_fence_reached (γ : KMNames) (pfx : GoString) (c R : w64) :
    fenceAt (EM := etcdModelOfKV (GF := GF) γ) pfx c R ⊢
      kmReachedAt γ (W64 1) ∗ etcdReached (EM := etcdModelOfKV γ) R := by
  unfold fenceAt
  rw [etcdModelOfKV_etcdState]
  unfold kmEtcdState
  iintro ⟨%s, #⟨%L, #HL, %Hr⟩, %Hc⟩
  ihave ⟨%l, #Hl, %Hp⟩ := kmLog_lb γ L $$ HL
  have hlen := Hp.length_le
  have hR : sint.Z R ≤ l.length := by simp only [List.length_cons] at hlen; omega
  isplitl []
  · unfold kmReachedAt
    iexists l; iframe Hl; ipureintro
    rw [show sint.Z (W64 1) = 1 by word]; omega
  unfold etcdReached
  iright
  iexists R
  isplitr
  · ipureintro; exact Int.le_refl _
  imodintro
  rw [etcdModelOfKV_etcdReachedAt]
  unfold kmReachedAt
  iexists l; iframe Hl; ipureintro; exact hR

omit [go_etcd_io.etcd.client.v3.Assumptions] in
/-- The session key shape fixes the prefix and the wire-size bound. -/
private theorem fence_key (γ : KMNames) (pfx k : GoString) (id c : w64) (t : Loc) (b : Bool)
    (hlen : pfx.length + 17 ≤ 2 ^ 28) :
    acquisition (EM := etcdModelOfKV (GF := GF) γ) pfx k id c t b ⊢
      ⌜pfx <+: k ∧ k.length ≤ 2 ^ 28⌝ ∗
      acquisition (EM := etcdModelOfKV γ) pfx k id c t b := by
  unfold acquisition
  iintro ⟨%Hk, #Hr, Hs⟩
  iframe Hr Hs
  ipureintro
  subst k
  refine ⟨⟨List.prefix_append _ _, ?_⟩, rfl⟩
  have := fmt.length_hexPad_zero_le (sint.Z id) (by word)
  rw [sessionKey, List.length_append]
  omega

/-- Once both waits have returned, a Commit of the concrete builder cannot
report both guards true. The first key may have expired or been released.
The caller may protect any union of prefixes containing this one. -/
theorem wp_fence_Commit [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api tp : Loc) (addr : List GoString)
    (γ : KMNames) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (P : GoString → Prop) (hW : γ.W = onePutLog P)
    (pfx k₁ k₂ : GoString) (id₁ id₂ c₁ c₂ R₁ R₂ : w64)
    (t₁ t₂ : Loc) (b₁ b₂ : Bool) (hid : id₁ ≠ id₂)
    (hp : ∀ k, pfx <+: k → P k) (hlen : pfx.length + 17 ≤ 2 ^ 28) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
        txnObjAt tp addr ci cd (fenceBuild k₁ k₂ c₁ c₂) ∗
        txnKvIs tp api ∗ isKv api γ.kv false ∗ kmInv γ ∗
        (fenceAt (EM := etcdModelOfKV γ) pfx c₁ R₁ ∗
          acquisition (EM := etcdModelOfKV γ) pfx k₁ id₁ c₁ t₁ b₁) ∗
        (fenceAt (EM := etcdModelOfKV γ) pfx c₂ R₂ ∗
          acquisition (EM := etcdModelOfKV γ) pfx k₂ id₂ c₂ t₂ b₂) }}
      (App (Val #(methods (txnIfaceOf tp).ty go!"Commit" (txnIfaceOf tp).v)) (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ (⌜err = GoInterface.nil⌝ ∗
          structFieldRef etcdserverpb.TxnResponse go!"Succeeded" resp ↦□ false)) }} := by
  iintro %Φ ⟨#Pc, Hlt, Hobj, #Htk, #Hkv, #Hinv, ⟨#F₁, A₁⟩, ⟨#F₂, A₂⟩⟩ HΦ
  ihave ⟨#H1, #Hr₁⟩ := km_fence_reached γ pfx c₁ R₁ $$ F₁
  ihave ⟨-, #Hr₂⟩ := km_fence_reached γ pfx c₂ R₂ $$ F₂
  ihave ⟨%lo, #Hlo, %Hle⟩ := fenceTxn_reached (EM := etcdModelOfKV γ) R₁ R₂ $$ [$Hr₁ $Hr₂]
  ihave ⟨%Hk₁, A₁⟩ := fence_key γ pfx k₁ id₁ c₁ t₁ b₁ hlen $$ A₁
  ihave ⟨%Hk₂, A₂⟩ := fence_key γ pfx k₂ id₂ c₂ t₂ b₂ hlen $$ A₂
  have hro := fenceTxn_readonly k₁ k₂ c₁ c₂
  iapply wp_fupd
  iapply (kv_txn_commit_km_of_keep api tp addr γ ci cd (fenceBuild k₁ k₂ c₁ c₂) lo pfx
    (fenceTxn_plain _ _ _ _) (fenceTxn_under _ _ _ _ _ Hk₁.1 Hk₂.1) (fenceTxn_exactGets _ _ _ _)
    (.inl ⟨hro, fenceTxn_linearizable _ _ _ _⟩) (fenceTxn_size _ _ _ _ Hk₁.2 Hk₂.2)
    (fun h => by cases hro.symm.trans h)) $$ [Hlt Hobj]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨Hlt, Hres, -⟩
  ihave #Hr := txnCommitResultTok_result (EM := etcdModelOfKV γ) pfx lo _ resp err $$ Hres
  simp only [fenceBuild]
  imod km_fenceTxn_exclusion P γ hW pfx k₁ k₂ id₁ id₂ c₁ c₂ R₁ R₂ lo
    (hp _ Hk₁.1) (hp _ Hk₂.1) t₁ t₂ b₁ b₂ resp err hid Hle.1 Hle.2 $$
    [$Hinv $F₁ $A₁ $F₂ $A₂ $Hr] with Hsafe
  imodintro
  iapply HΦ
  iframe

end client
end concurrency
end EtcdGrove
end Perennial

#print axioms Perennial.EtcdGrove.client.kv_txn_commit_km_of_keep
#print axioms Perennial.EtcdGrove.concurrency.wp_fence_If
#print axioms Perennial.EtcdGrove.concurrency.wp_fence_Then
#print axioms Perennial.EtcdGrove.concurrency.wp_fence_Commit
