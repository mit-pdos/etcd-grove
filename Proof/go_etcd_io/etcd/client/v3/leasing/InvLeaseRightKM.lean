/-
**The ledger's right is one at etcd's KV** (#102 item 14). Lean-first (no Rocq counterpart).

`kmTxnRight_ledger`: over a KV that keeps the ledger `ℓ` (`kmInvR γ (leaseR ℓ)`), `ledgerRight ℓ P` is a right to commit
at the adapter's model, if the transactions `P` admits are ones a client can send and keep the KV's property.
`leasingTxn_ok`, `leasingTxn_keep`: what leasing sends is, if its user's transactions are (`leasingUserOk`) and it deletes
no range. (`deleteRangeRPC` sends a keys-only get, whose records etcd answers with their leases cleared, which
`txnRespOwn` does not allow: `issues/etcd-range-keys-only-lease.md`.)
-/
module

public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeaseRight
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeaseRecords
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingWrites
public import Proof.go_etcd_io.etcd.client.v3.KMTxnRight

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace Perennial.EtcdGrove.leasing

open Iris Iris.BI Iris.ProofMode mvcc txn client go_etcd_io.etcd.server.v3.etcdserver

section shapes
variable [GooseExts]

/-- **A user's transaction the deployed KV serves through leasing**: not nested, gets of the current state that etcd
answers as the model says, no lease named, and no key written twice. -/
def leasingUserOk (u : TxnModel) : Prop :=
  (∀ op ∈ u.thenOps ++ u.elseOps, client.TxnOp.plain op ∧ ∀ g, op = .get g → g.getExact) ∧
    txnPlainK (txnWireOf u) ∧ txnKeysNodup (txnWireOf u)

theorem opsServed_left {u : TxnModel} (h : leasingUserOk u) : opsServed u.thenOps ∧ opsServed u.elseOps :=
  ⟨opsServed_plain fun o ho => h.1 o (List.mem_append_left _ ho),
    opsServed_plain fun o ho => h.1 o (List.mem_append_right _ ho)⟩

theorem opServed_single {top : TxnOp} (h : leasingUserOk (singleTxn top)) : opServed top :=
  (opsServed_left h).1.1

/-- Gets of lease records are exact. -/
theorem leaseKeysGet_exact (pfx k e : GoString) : (leaseKeysGet pfx k e).getExact := by
  simp [leaseKeysGet, OpFull.getExact, op_simps] <;> word

theorem opsServed_leaseGets {pfx : GoString} {fs : List OpFull} (hf : ∀ f ∈ fs, ∃ k e, f = leaseKeysGet pfx k e) :
    opsServed (fs.map TxnOp.get) := by
  refine opsServed_plain fun o ho => ?_
  obtain ⟨f, hm, rfl⟩ := List.mem_map.1 ho
  refine ⟨trivial, fun g e => ?_⟩
  cases e
  obtain ⟨k, e, rfl⟩ := hf f hm
  exact leaseKeysGet_exact pfx k e

theorem depth_flat {ops : List TxnOp} (h : ∀ o ∈ ops, client.TxnOp.plain o) : txnOpsDepth (ops.map opWire) ≤ 2 :=
  txnOpsDepth_le fun o ho => by
    obtain ⟨o', hm, rfl⟩ := List.mem_map.1 ho
    have := h o' hm
    cases o' <;> simp_all [client.TxnOp.plain, opWire, txnOpDepth]

/-- **What leasing sends is a transaction the client can send.** -/
theorem leasingTxn_ok (γ : KMNames) (hlm : γ.kv.lm = .revocable) {pfx : GoString} {U : TxnModel → Prop}
    (hU : ∀ u, U u → leasingUserOk u) (hr : ∀ k e, e ≠ [] → ¬ admitsDelete U k e) {t : TxnModel}
    (ht : leasingTxn pfx U t) : kmTxnOk γ t := by
  obtain ⟨hw, hm⟩ := leasingTxn_mode (fun u hu => (hU u hu).2.1) ht
  have hsd : txnServed t ∧ txnDepthOk (txnWireOf t) := by
    have hflat : ∀ t : TxnModel, (∀ op ∈ t.thenOps ++ t.elseOps, client.TxnOp.plain op ∧ ∀ g, op = .get g → g.getExact) →
        txnServed t ∧ txnDepthOk (txnWireOf t) := fun t h =>
      ⟨⟨opsServed_plain fun o ho => h o (List.mem_append_left _ ho),
        opsServed_plain fun o ho => h o (List.mem_append_right _ ho)⟩,
        txnWireDepthOk_of_plain t ⟨fun o ho => (h o (List.mem_append_left _ ho)).1,
          fun o ho => (h o (List.mem_append_right _ ho)).1⟩⟩
    have hone : ∀ top, U (singleTxn top) → client.TxnOp.plain top ∧ ∀ g, top = .get g → g.getExact :=
      fun top hu => (hU _ hu).1 top (by simp [singleTxn])
    cases ht with
    | acquire k id o _ ho =>
      apply hflat
      simp only [acquireTxn, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, _root_.or_false]
      rintro op (rfl | rfl | rfl | rfl)
      · exact ⟨trivial, fun g e => by cases e; exact ho.2.2.2⟩
      · exact ⟨trivial, fun g e => by cases e⟩
      · exact ⟨trivial, fun g e => by cases e; exact ho.2.2.2⟩
      · exact ⟨trivial, fun g e => by cases e; exact (latestGet_opGet _).2.2.2⟩
    | modify k top g _ hu =>
      apply hflat
      simp only [List.append_nil, List.mem_singleton]
      rintro op rfl
      exact hone _ hu
    | revoke k top g h =>
      apply hflat
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, _root_.or_false]
      rintro op (rfl | rfl)
      · rcases h with ⟨o, rfl, ho⟩ | ⟨-, hu⟩
        · exact ⟨trivial, fun g e => by cases e; exact ho.2.2.2⟩
        · exact hone _ hu
      · exact ⟨trivial, fun g e => by cases e⟩
    | deleteRange k e m he hu => exact (hr k e he hu).elim
    | rescind k g =>
      apply hflat
      simp only [List.append_nil, List.mem_singleton]
      rintro op rfl
      exact ⟨trivial, fun g e => by cases e⟩
    | user u gs fs hu _ hf =>
      have h := hU u hu
      refine ⟨⟨⟨opsServed_left h, by simp⟩, opsServed_leaseGets hf⟩, ?_⟩
      have h1 := depth_flat fun o ho => (h.1 o (List.mem_append_left _ ho)).1
      have h2 := depth_flat fun o ho => (h.1 o (List.mem_append_right _ ho)).1
      have h3 : txnOpsDepth ((fs.map TxnOp.get).map opWire) ≤ 2 := depth_flat fun o ho => by
        obtain ⟨f, -, rfl⟩ := List.mem_map.1 ho; trivial
      unfold txnDepthOk txnModelDepth EtcdPb.pbRecursionLimit
      simp only [txnWireOf, List.map_cons, List.map_nil, opWire_txn, txnOpsDepth, txnOpDepth]
      split <;> split <;> omega
  exact ⟨hw, hsd.1, hsd.2, hm.imp_right fun h => ⟨hlm, h⟩⟩

/-- A lease no operation names is on no key it shouldn't be. -/
theorem opsLeaseOk_plainK (P : GoString → Prop) : ∀ ops : List TxnOp, (∀ o ∈ ops, client.TxnOp.plain o) →
    opsPlainK (ops.map opWire) → opsLeaseOk P ops
  | [], _, _ => trivial
  | op :: ops, hp, h => by
    simp only [List.map_cons, opsPlainK] at h
    refine ⟨?_, opsLeaseOk_plainK P ops (fun o ho => hp o (List.mem_cons_of_mem _ ho)) h.2⟩
    have h0 := h.1
    cases op with
    | txn _ _ _ => exact (hp _ List.mem_cons_self).elim
    | put k v l => simp only [opWire, opPlainK] at h0; simp [opLeaseOk, h0]
    | putIgnVal k l =>
      simp only [opWire, opPlainK] at h0
      rcases h0 with rfl | rfl <;> simp [opLeaseOk]
    | _ => simp [opLeaseOk]

theorem allGets_map (fs : List OpFull) : allGets (fs.map TxnOp.get) := by
  induction fs with
  | nil => trivial
  | cons f fs ih => exact ih

theorem opsLeaseOk_gets (P : GoString → Prop) (fs : List OpFull) : opsLeaseOk P (fs.map TxnOp.get) := by
  induction fs with
  | nil => trivial
  | cons f fs ih => exact ⟨by simp [opLeaseOk], ih⟩

/-- **Nested alone, a transaction writes no key twice** if it doesn't by itself. -/
theorem nested_nodup (u : TxnModel) (gs : List CmpModel) (fs : List OpFull) (h : txnKeysNodup (txnWireOf u)) :
    txnKeysNodup (txnWireOf { cmps := gs, thenOps := [.txn u.cmps u.thenOps u.elseOps], elseOps := fs.map .get }) := by
  intro s r hs
  unfold TxnModel.branch
  split
  · have h := h s r hs
    simp only [txnWireOf, List.map_cons, List.map_nil, opWire_txn, srvOps_cons, srvOps_nil, List.append_nil, srvOp]
    have h : ∀ b, u.cmps.all (cmpHolds s) = b →
        ((srvOps s r s (if b = true then u.thenOps.map opWire else u.elseOps.map opWire)).1.map Change.key).Nodup := by
      rintro b rfl; exact h
    cases hc : u.cmps.all (cmpHolds s)
    · exact h false hc
    · exact h true hc
  · have h0 : (srvOps s r s ((fs.map TxnOp.get).map opWire)).1 = [] := by
      rw [srvOps_map_opWire]
      exact allGets_run s r _ s (allGets_map fs)
    simp only [txnWireOf, h0]
    exact List.nodup_nil

/-- **What leasing sends keeps leases on lease records and writes each key once.** -/
theorem leasingTxn_keep {pfx : GoString} {U : TxnModel → Prop} (hU : ∀ u, U u → leasingUserOk u)
    (hr : ∀ k e, e ≠ [] → ¬ admitsDelete U k e) {t : TxnModel} (ht : leasingTxn pfx U t) (σ : KVState)
    (hσ : KMStateOk σ) (h : leasingLog pfx σ.changes) :
    leasingLog pfx (kvOpStep (.txn (txnWireOf t)) σ).changes := by
  have hone : ∀ top, U (singleTxn top) → opsLeaseOk (fun k => pfx <+: k) [top] ∧ oneWrite [top] := fun top hu => by
    have h := hU _ hu
    have hp := h.1 top (by simp [singleTxn])
    refine ⟨opsLeaseOk_plainK _ [top] (by simpa using hp.1) (by simpa [singleTxn, txnWireOf] using h.2.1.1), ?_⟩
    cases top <;> first | trivial | exact hp.1.elim
  have hget : ∀ o, opsLeaseOk (fun k => pfx <+: k) [TxnOp.get o] ∧ oneWrite [TxnOp.get o] := fun o =>
    ⟨⟨by simp [opLeaseOk], trivial⟩, trivial⟩
  cases ht with
  | acquire k id o _ _ =>
    refine leasingLog_txn pfx _ ?_ (oneWrite_nodup _ ?_ ?_) σ hσ h <;>
      simp [acquireTxn, opsLeaseOk, opLeaseOk, oneWrite, allGets]
  | modify k top g _ hu =>
    exact leasingLog_txn pfx { cmps := [leaseGuard pfx k [] g], thenOps := [top], elseOps := [] }
      ⟨(hone top hu).1, trivial⟩ (oneWrite_nodup _ (hone top hu).2 trivial) σ hσ h
  | revoke k top g hk =>
    have h1 : opsLeaseOk (fun k => pfx <+: k) [top] ∧ oneWrite [top] := by
      rcases hk with ⟨o, rfl, -⟩ | ⟨-, hu⟩
      · exact hget o
      · exact hone top hu
    exact leasingLog_txn pfx _ ⟨h1.1, by simp [opsLeaseOk, opLeaseOk]⟩
      (oneWrite_nodup _ h1.2 (by simp [oneWrite, allGets])) σ hσ h
  | deleteRange k e m he hu => exact (hr k e he hu).elim
  | rescind k g => exact leasingLog_rescind pfx k g σ hσ h
  | user u gs fs hu _ _ =>
    have hk := hU u hu
    refine leasingLog_txn pfx
      { cmps := gs, thenOps := [.txn u.cmps u.thenOps u.elseOps], elseOps := fs.map .get }
      ⟨⟨⟨?_, ?_⟩, trivial⟩, opsLeaseOk_gets _ fs⟩ (nested_nodup u gs fs hk.2.2) σ hσ h
    · exact opsLeaseOk_plainK _ _ (fun o ho => (hk.1 o (List.mem_append_left _ ho)).1) hk.2.1.1
    · exact opsLeaseOk_plainK _ _ (fun o ho => (hk.1 o (List.mem_append_right _ ho)).1) hk.2.1.2

end shapes

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- **The ledger's right is one at the adapter's model** (see the file header). -/
theorem kmTxnRight_ledger (γ : KMNames) (ℓ : LeaseLedger) (P : TxnModel → Prop) (pfx : GoString)
    (hW : ∀ l, γ.W l → LeasedUnder (fun k => ℓ.pfx <+: k) l) (hok : ∀ t, P t → kmTxnOk γ t)
    (hkeep : ∀ t, P t → ∀ σ : KVState, KMStateOk σ → γ.W σ.changes → γ.W (kvOpStep (.txn (txnWireOf t)) σ).changes) :
    kmInvR γ (leaseR ℓ) ⊢ kmTxnRight (GF := GF) γ pfx (ledgerRight (EM := etcdModelOfKV γ) ℓ P) := by
  iintro #Hinv
  unfold kmTxnRight
  iintro !> %t %Φ %l0 HR #Hl0
  iunfold ledgerRight at HR
  icases HR with ⟨%A, %hA, HA, HΦ⟩
  ileft
  isplitl []
  · ipureintro; exact hok t hA.1
  ihave Hau := ledgerRight_write_au γ ℓ l0 t A hW (hkeep t hA.1) hA.2 $$ [$Hinv $Hl0 $HA]
  iapply kvOpAu1_wand γ.kv _ _ _
  iframe Hau
  iintro %σ ⟨HQ, HA, %hq⟩
  ihave #Hlb : monoListLbOwn γ.ch σ.changes $$ [HQ]
  · iunfold kmWriteQ at HQ
    icases HQ with ⟨-, #H, -⟩
    iexact H
  iframe HQ
  iintro %hm
  obtain ⟨hlog, -, h63, hrev⟩ := hm
  have h63 := h63.lt
  iapply HΦ
  iapply leaseHeld_of γ ℓ (.txn (txnWireOf t)) A σ hlog (by omega) _ hrev hq
  iframe Hlb HA

end ghost

end Perennial.EtcdGrove.leasing
