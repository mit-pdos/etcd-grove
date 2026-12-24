/-
**The leasing protocol at the clients' model of etcd** (#102 item 14, step D): what a tracked key's holder
(`leaseHolder`, `InvLeaseLedger.lean`) gives a leasing client. Lean-first (no Rocq counterpart).

* `leaseHolder_quiet`: at any state of etcd the client read, at or after the holder's revision, `leaseQuiet`
  (`InvLeaseQuiet.lean`): so the key's record there is the cached one while the lease record lives (`leaseQuiet_stable`).
* `ledgerRight ℓ P`: **the right to commit a transaction** over the KV that keeps the ledger `ℓ`. It takes the holders
  of the tracked keys the transaction may change while leased (`txnFree` for the others), and promises them back, with
  `leaseQuiet` up to the transaction, if it is answered (`leaseHeld`). On an error nothing comes back: the
  transaction may still commit (`issues/leasing-late-write-stale-cache.md`).
* `ledgerRight_free`: a transaction free for every tracked key needs no holder. The leasing library's `acquire`, its
  `rescind`, its lease keys' `REVOKE` and any write guarded by "no lease record" are free.
* `ledgerRight_write_au`, `leaseHeld_of`: the two ends of a proof that a KV takes this right: the write update made
  from the holders, and the promise from what the update gave at the state `σ` it met.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeaseLedger
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeaseQuiet

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.leasing

open Iris Iris.BI Iris.ProofMode mvcc txn client

set_option linter.unusedSectionVars false

/-! ## The shapes that are free -/

section shapes
variable [GooseExts]

theorem opsSkip_gets (k : GoString) (os : List OpFull) : opsSkip k (os.map TxnOp.get) := by
  induction os with
  | nil => exact trivial
  | cons o os ih => exact ⟨trivial, ih⟩

/-- A lease record's key is not a data key. -/
theorem leaseKey_ne {pfx k : GoString} (hk : LeasingDataKey pfx k) (k' : GoString) : pfx ++ k' ≠ k := by
  rintro rfl
  exact hk (List.prefix_append _ _)

/-- `acquire`'s transaction writes only a lease record. -/
theorem acquireTxn_free {pfx k : GoString} (hk : LeasingDataKey pfx k) (k' : GoString) (id : w64) (o : OpFull) :
    txnFree pfx k (acquireTxn k' (pfx ++ k') id o) :=
  ⟨⟨trivial, trivial, trivial⟩, Or.inl ⟨trivial, leaseKey_ne hk k', trivial⟩⟩

/-- `rescind`'s transaction deletes only a lease record. -/
theorem rescind_free {pfx k : GoString} (hk : LeasingDataKey pfx k) (k' : GoString) (cs : List CmpModel) :
    txnFree pfx k { cmps := cs, thenOps := [.delete (opDeleteModel (pfx ++ k') [])], elseOps := [] } := by
  refine ⟨trivial, Or.inl ⟨?_, trivial⟩⟩
  have : k ≠ pfx ++ k' := (leaseKey_ne hk k').symm
  simp [opSkips, opDeleteModel, opFold, OpFull.deleteInit, OpFull.newOp, OpModel.zero, Perennial.EtcdGrove.inRange, this]

/-- A write of another key, whatever its guard, with `revoke`'s `Else` or none. -/
theorem modify_other_free {pfx k : GoString} {top : TxnOp} (hs : opSkips k top) (cs : List CmpModel)
    (es : List TxnOp) (he : opsSkip k es) : txnFree pfx k { cmps := cs, thenOps := [top], elseOps := es } :=
  ⟨he, Or.inl ⟨hs, trivial⟩⟩

/-- **A write guarded by "no lease record"** (`g ≤ 1`: what a leasing KV that does not cache the key sends). -/
theorem modify_absent_free {pfx k : GoString} {top : TxnOp} {g : w64} (hg : sint.Z g ≤ 1) (es : List TxnOp)
    (he : opsSkip k es) : txnFree pfx k { cmps := [leaseGuard pfx k [] g], thenOps := [top], elseOps := es } :=
  ⟨he, Or.inr ⟨g, hg, List.mem_singleton.2 rfl⟩⟩

/-- `revoke`'s `Else`, marking the lease record. -/
theorem revokeElse_skip {pfx k : GoString} (hk : LeasingDataKey pfx k) (k' v : GoString) :
    opsSkip k [.putKeep (pfx ++ k') v] := ⟨leaseKey_ne hk k', trivial⟩

/-- `serverTxn`'s transaction, whose user's operations leave the key alone. -/
theorem serverTxn_free {pfx k : GoString} (u : TxnModel) (gs : List CmpModel) (fs : List OpFull)
    (ht : opsSkip k u.thenOps) (he : opsSkip k u.elseOps) :
    txnFree pfx k { cmps := gs, thenOps := [.txn u.cmps u.thenOps u.elseOps], elseOps := fs.map .get } :=
  ⟨opsSkip_gets k fs, Or.inl ⟨⟨ht, he⟩, trivial⟩⟩

end shapes

/-! ## Did the transaction write? -/

section wrote
variable [GooseExts]

mutual
/-- An operation changed nothing exactly if its result says so, nested transactions included. -/
theorem srvOp_wrote (s₀ : List EtcdKv) (r : w64) :
    ∀ (s : List EtcdKv) (op : TxnOp), (srvOp s₀ r s op).1 = [] ↔ (srvOp s₀ r s op).2.wrote = false
  | s, .get o => by simp [srvOp, TxnOpResult.wrote]
  | s, .put k v l => by simp [srvOp, TxnOpResult.wrote]
  | s, .putKeep k v => by simp [srvOp, TxnOpResult.wrote]
  | s, .putIgnVal k l => by simp [srvOp, TxnOpResult.wrote]
  | s, .delete o => by simp [srvOp, TxnOpResult.wrote]
  | s, .txn cs ts es => by
    simp only [srvOp]
    split
    · have h := srvOps_wrote s₀ r s ts
      rw [txnWrote, ← TxnOpResult.wroteL_eq] at h
      simpa only [TxnOpResult.wrote] using h
    · have h := srvOps_wrote s₀ r s es
      rw [txnWrote, ← TxnOpResult.wroteL_eq] at h
      simpa only [TxnOpResult.wrote] using h

theorem srvOps_wrote (s₀ : List EtcdKv) (r : w64) :
    ∀ (s : List EtcdKv) (ops : List TxnOp), (srvOps s₀ r s ops).1 = [] ↔ txnWrote (srvOps s₀ r s ops).2 = false
  | s, [] => by simp [srvOps, txnWrote]
  | s, op :: ops => by
    have h1 := srvOp_wrote s₀ r s op
    have h2 := srvOps_wrote s₀ r (applyChanges r s (srvOp s₀ r s op).1) ops
    rw [srvOps_cons]
    simp only [List.append_eq_nil_iff, h1, h2, txnWrote, List.any_cons, Bool.or_eq_false_iff]
end

/-- **A committed transaction makes a revision exactly if its results say it wrote** (`leaseHeld_of`'s `hw`). -/
theorem commit_rev_wrote (σ : KVState) (r : w64) (t : TxnModel) :
    (σ.commit (srvRunTxn r σ.kvs t).2.1).rev = if txnWrote (srvRunTxn r σ.kvs t).2.2 then σ.rev + 1 else σ.rev := by
  have h : (srvRunTxn r σ.kvs t).2.1 = [] ↔ txnWrote (srvRunTxn r σ.kvs t).2.2 = false :=
    srvOps_wrote σ.kvs r σ.kvs (t.branch (txnOk σ.kvs t))
  by_cases hw : txnWrote (srvRunTxn r σ.kvs t).2.2 = true
  · rw [if_pos hw]
    exact KVState.commit_rev σ _ (fun e => absurd hw (by rw [h.1 e]; exact Bool.false_ne_true))
  · rw [if_neg hw, h.2 (Bool.eq_false_iff.2 hw), KVState.commit_nil]

end wrote

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-! ## The model -/

theorem kvOf_underPfx_nil (s : List EtcdKv) (k : GoString) : kvOf (underPfx [] s) k = findKey k s := by
  unfold underPfx
  rw [List.filter_eq_self.2 (fun v _ => by simp)]
  rfl

/-- **A log the client saw, quiet for `k` after `n`, gives `leaseQuiet`** up to any of its revisions. -/
theorem leaseQuiet_of_log (γ : KMNames) (pfx k : GoString) (n b : Nat) (L : Log) (hb : b < L.length)
    (hn : n < 2 ^ 63) (h : quietLog pfx k n L) :
    kmLog (GF := GF) γ L ⊢ leaseQuiet (EM := etcdModelOfKV γ) pfx k (W64 (n : Int)) (W64 (b : Int)) := by
  iintro #HL
  ihave %Hwf : ⌜L.length < 2 ^ 63⌝ $$ []
  · iunfold kmLog at HL
    icases HL with ⟨%l, -, %H⟩
    ipureintro; exact H.2.2.1
  have hzn : sint.Z (W64 (n : Int)) = n := by word
  have hzb : sint.Z (W64 (b : Int)) = b := by word
  unfold leaseQuiet
  iexists (fun z => underPfx [] (stateAt L z.toNat))
  isplitl []
  · imodintro
    iintro %r %hr
    rw [hzn, hzb] at hr
    rw [etcdModelOfKV_etcdState]
    unfold kmEtcdState
    iexists L
    iframe HL
    ipureintro
    exact ⟨by omega, by omega, rfl⟩
  ipureintro
  rw [hzn, hzb]
  refine ⟨fun z _ _ => stateAtPfx_wf L z.toNat [], fun z h1 h2 hne => ?_⟩
  simp only [kvOf_underPfx_nil] at hne ⊢
  have e : z.toNat = (z - 1).toNat + 1 := by omega
  rw [e] at hne
  exact h (z - 1).toNat (by omega) (by omega) (Ne.symm hne)

/-- **What a holder knows of a state of etcd the client read**, at or after its revision: the key was quiet since. -/
theorem leaseHolder_quiet (γ : KMNames) (ℓ : LeaseLedger) (k : GoString) (n : Nat) (m : w64) (s : List EtcdKv)
    (hn : (n : Int) ≤ sint.Z m) :
    kmInvR γ (leaseR ℓ) ∗ leaseHolder (GF := GF) ℓ k n ∗ (etcdModelOfKV γ).etcdState m [] s ⊢
      |={⊤}=> (leaseHolder ℓ k n ∗ leaseQuiet (EM := etcdModelOfKV γ) ℓ.pfx k (W64 (n : Int)) m) := by
  iintro ⟨#Hinv, Hh, Hs⟩
  rw [etcdModelOfKV_etcdState]
  icases (kmEtcdState_elim γ m [] s) $$ Hs with ⟨%L, #HL, %H⟩
  imod (leaseHolder_log γ ℓ k n L) $$ [$Hinv $Hh $HL] with ⟨Hh, %Hq⟩
  imodintro
  iframe Hh
  have hm : m = W64 (((sint.Z m).toNat : Nat) : Int) := by word
  have hm63 : sint.Z m < 2 ^ 63 := by word
  have hlaw := leaseQuiet_of_log (GF := GF) γ ℓ.pfx k n (sint.Z m).toNat L (by omega) (by omega) Hq.2
  rw [← hm] at hlaw
  iapply hlaw $$ HL

/-- **A leased value is stable.** The holder of `k`, whose own last change is at or before `a`, reads etcd at `a` and at
`b ≥ a`. If at `b` there is a lease record of `k` created by `a`, then it was there at `a` too, and `k`'s record at `b` is
the one at `a`. For the holder's cache: an entry exact at `a` is etcd's record at every later revision until its lease
record is deleted, as long as the holder does not change `k`. -/
theorem leaseHolder_stable (γ : KMNames) (ℓ : LeaseLedger) (k : GoString) (n : Nat) (a b : w64)
    (sa sb : List EtcdKv) (lb : EtcdKv) (hna : (n : Int) ≤ sint.Z a) (hab : sint.Z a ≤ sint.Z b)
    (hlb : kvOf sb (ℓ.pfx ++ k) = some lb) (hc : sint.Z lb.createRev ≤ sint.Z a) :
    kmInvR γ (leaseR ℓ) ∗ leaseHolder (GF := GF) ℓ k n ∗ (etcdModelOfKV γ).etcdState a [] sa ∗
        (etcdModelOfKV γ).etcdState b [] sb ⊢
      |={⊤}=> (leaseHolder ℓ k n ∗ ⌜(∃ la, kvOf sa (ℓ.pfx ++ k) = some la) ∧ kvOf sb k = kvOf sa k⌝) := by
  haveI : Persistent ((etcdModelOfKV (GF := GF) γ).etcdState b [] sb) := by
    rw [etcdModelOfKV_etcdState]; unfold kmEtcdState; infer_instance
  iintro ⟨#Hinv, Hh, Ha, #Hb⟩
  imod (leaseHolder_quiet γ ℓ k n b sb (by omega)) $$ [$Hinv $Hh $Hb] with ⟨Hh, #Hq⟩
  imodintro
  iframe Hh
  ihave #Hq := leaseQuiet_mono (EM := etcdModelOfKV γ) ℓ.pfx k (W64 (n : Int)) b a b (by word) (Int.le_refl _) $$ Hq
  iapply (leaseQuiet_stable (EM := etcdModelOfKV γ) ℓ.pfx k a b sa sb lb hab hlb hc)
  iframe Hq Ha Hb

/-! ## The right to commit -/

/-- **What the holders are worth after a transaction** answered at the revision `r`: if it wrote, it made `r`, each
holder's revision is `r` and its key was quiet up to the state the transaction met; if not, they are as they were, and
their keys quiet up to `r`. -/
def leaseHeld [EM : EtcdModel GF] (ℓ : LeaseLedger) (A : List (GoString × Nat)) (wrote : Bool) (r : w64) : IProp GF :=
  iprop([∗list] x ∈ A,
    if wrote then leaseHolder ℓ x.1 (sint.Z r).toNat ∗ leaseQuiet ℓ.pfx x.1 (W64 (x.2 : Int)) (r - W64 1) ∗
      ⌜(x.2 : Int) < sint.Z r⌝
    else leaseHolder ℓ x.1 x.2 ∗ leaseQuiet ℓ.pfx x.1 (W64 (x.2 : Int)) r ∗ ⌜(x.2 : Int) ≤ sint.Z r⌝)

/-- **The right to commit the transaction `t`** over a KV that keeps the ledger `ℓ` and takes the transactions `P`
admits: the holders of the tracked keys `t` isn't free for; `Φ r s` is what the caller makes of their return (`leaseHeld`)
when `t` is answered at `r` on the state `s`. -/
def ledgerRight [EM : EtcdModel GF] (ℓ : LeaseLedger) (P : TxnModel → Prop) (t : TxnModel)
    (Φ : w64 → List EtcdKv → IProp GF) : IProp GF :=
  iprop(∃ A : List (GoString × Nat), ⌜P t ∧ ∀ k ∈ ℓ.keys, k ∉ A.map Prod.fst → txnFree ℓ.pfx k t⌝ ∗
    leaseHolders ℓ A ∗ ∀ (r : w64) (s : List EtcdKv), leaseHeld ℓ A (txnWrote (runTxn r s t).2.2) r -∗ Φ r s)

/-- **A transaction free for every tracked key is anybody's**, as often as they like. -/
theorem ledgerRight_free [EM : EtcdModel GF] (ℓ : LeaseLedger) (P : TxnModel → Prop) (t : TxnModel) (hP : P t)
    (hf : ∀ k ∈ ℓ.keys, txnFree ℓ.pfx k t) :
    ⊢ ledgerRight (GF := GF) ℓ P t (fun _ _ => iprop(True)) := by
  unfold ledgerRight
  iexists []
  isplitl []
  · ipureintro; exact ⟨hP, fun k hk _ => hf k hk⟩
  isplitl []
  · unfold leaseHolders; iempintro
  iintro %r %s -
  itrivial

/-- The write update a KV makes from the right's holders. -/
theorem ledgerRight_write_au (γ : KMNames) (ℓ : LeaseLedger) (l0 : List (List Change)) (t : TxnModel)
    (A : List (GoString × Nat)) (hW : ∀ l, γ.W l → LeasedUnder (fun k => ℓ.pfx <+: k) l)
    (hkeep : ∀ σ : KVState, KMStateOk σ → γ.W σ.changes → γ.W (kvOpStep (.txn (txnWireOf t)) σ).changes)
    (hf : ∀ k ∈ ℓ.keys, k ∉ A.map Prod.fst → txnFree ℓ.pfx k t) :
    kmInvR γ (leaseR ℓ) ∗ monoListLbOwn γ.ch l0 ∗ leaseHolders (GF := GF) ℓ A ⊢
      kvOpAu1 γ.kv (.txn (txnWireOf t)) (fun σ => iprop(kmWriteQ γ l0 (.txn (txnWireOf t)) σ ∗
        leaseHolders ℓ (A.map fun x => (x.1, heldRev (.txn (txnWireOf t)) σ x.2)) ∗
        ⌜∀ x ∈ A, x.2 ≤ σ.rev ∧ quietLog ℓ.pfx x.1 x.2 σ.log⌝)) :=
  leaseR_write_au γ ℓ l0 _ A hW hkeep fun k hk hn => txnFree_wire (hf k hk hn)

/-- **The promise kept**: from what the write update gave at the state `σ` the operation met, the holders after the
reply. The reply's revision `r` is the one the operation made if it wrote, else `σ`'s. -/
theorem leaseHeld_of (γ : KMNames) (ℓ : LeaseLedger) (op : KVOp) (A : List (GoString × Nat)) (σ : KVState)
    (hok : kvLogOk σ) (hr : σ.rev + 1 < 2 ^ 63) (wrote : Bool)
    (hw : (kvOpStep op σ).rev = if wrote then σ.rev + 1 else σ.rev)
    (hq : ∀ x ∈ A, x.2 ≤ σ.rev ∧ quietLog ℓ.pfx x.1 x.2 σ.log) :
    monoListLbOwn γ.ch σ.changes ∗ leaseHolders (GF := GF) ℓ (A.map fun x => (x.1, heldRev op σ x.2)) ⊢
      leaseHeld (EM := etcdModelOfKV γ) ℓ A wrote (W64 (((kvOpStep op σ).rev : Nat) : Int)) := by
  have hlen := (kvLogOk_log hok).2.2.2
  iintro ⟨#Hlb, HA⟩
  ihave #HL := kmLog_take γ σ σ.rev hok $$ Hlb
  rw [List.take_of_length_le (by omega)]
  unfold leaseHeld
  iunfold leaseHolders at HA
  rw [BigSepL.bigSepL_map]
  have hbig : ∀ B : List (GoString × Nat), (∀ x ∈ B, x ∈ A) →
      kmLog γ σ.log ∗ ([∗list] x ∈ B, leaseHolder (GF := GF) ℓ x.1 (heldRev op σ x.2)) ⊢
        [∗list] x ∈ B, (if wrote then leaseHolder ℓ x.1 (sint.Z (W64 (((kvOpStep op σ).rev : Nat) : Int))).toNat ∗
            leaseQuiet (EM := etcdModelOfKV γ) ℓ.pfx x.1 (W64 (x.2 : Int)) (W64 (((kvOpStep op σ).rev : Nat) : Int) - W64 1) ∗
            ⌜(x.2 : Int) < sint.Z (W64 (((kvOpStep op σ).rev : Nat) : Int))⌝
          else leaseHolder ℓ x.1 x.2 ∗
            leaseQuiet (EM := etcdModelOfKV γ) ℓ.pfx x.1 (W64 (x.2 : Int)) (W64 (((kvOpStep op σ).rev : Nat) : Int)) ∗
            ⌜(x.2 : Int) ≤ sint.Z (W64 (((kvOpStep op σ).rev : Nat) : Int))⌝) := by
    intro B
    induction B with
    | nil => intro _; iintro -; iempintro
    | cons x B ih =>
      intro hB
      iintro ⟨#HL, HB⟩
      icases (BigSepL.bigSepL_cons).1 $$ HB with ⟨Hx, HB⟩
      iapply (BigSepL.bigSepL_cons).2
      isplitl [Hx]
      · obtain ⟨h1, h2⟩ := hq x (hB x (List.mem_cons_self ..))
        cases wrote with
        | true =>
          simp only [↓reduceIte] at hw ⊢
          have e1 : (sint.Z (W64 (((kvOpStep op σ).rev : Nat) : Int))).toNat = heldRev op σ x.2 := by
            unfold heldRev; rw [if_pos hw, hw]; word
          have e2 : W64 (((kvOpStep op σ).rev : Nat) : Int) - W64 1 = W64 (σ.rev : Int) := by
            rw [hw]; push_cast; word
          have e3 : (x.2 : Int) < sint.Z (W64 (((kvOpStep op σ).rev : Nat) : Int)) := by rw [hw]; word
          rw [e1, e2]
          iframe Hx
          isplitl []
          · iapply leaseQuiet_of_log γ ℓ.pfx x.1 x.2 σ.rev σ.log (by omega) (by omega) h2 $$ HL
          · ipureintro; exact e3
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
          have e1 : heldRev op σ x.2 = x.2 := by unfold heldRev; rw [if_neg (by omega)]
          have e3 : (x.2 : Int) ≤ sint.Z (W64 (((kvOpStep op σ).rev : Nat) : Int)) := by rw [hw]; word
          rw [e1]
          iframe Hx
          isplitl []
          · rw [hw]
            iapply leaseQuiet_of_log γ ℓ.pfx x.1 x.2 σ.rev σ.log (by omega) (by omega) h2 $$ HL
          · ipureintro; exact e3
      · iapply ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
        iframe HL HB
  iapply hbig A (fun _ h => h)
  iframe HL HA

end ghost

end Perennial.EtcdGrove.leasing
