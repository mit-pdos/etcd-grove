/- Lean-first (no Rocq counterpart).

# The quota workload of `examples/etcd/dist/client`: its vocabulary (#102 item 16, 2026-12-24)

`RunQuota` alone writes the cluster's KV and alone disarms its alarms (`quotaShare`). Its invariant `quInv` keeps the right
to step the store with one of three phases, which only grow (`g.p`):

- `0`, filling: every key put is there; the right to disarm is not spent;
- `1`, the alarm listed (`alarmListed`, at a revision the store has reached): the right to disarm is not spent, so no write
  fires (`alarmListed_noWrite`); the store changes only by the holder of the other half of `g.c`, the workload's `Delete`;
- `2`, recovering: the workload may disarm, and nothing is said of the store but that a key put outside the fill is there.

The workload's own thread holds the token `g.t` until it enters the last phase (`quRecover`), so that a write that
succeeds before is a contradiction (`quPhase_absurd`): a write begun in phase `1` fires only in phase `2`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QuotaDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CompactWorkDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KVWorkDefs
public import Proof.go_etcd_io.etcd.client.v3.KVPast
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.TxnRun

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist

/-! ## Pure part -/

section pure
variable [GooseExts]

/-- The fill's prefix (`quotaFillPrefix`). -/
abbrev quFill : GoString := go!"qu/fill/"

/-- A value of the workload's size (`quotaValue`). -/
def quSized (v : GoString) : Prop := v.length = 16384

/-- The key `k` is in the store with a value of the workload's size. -/
def quHas (kvs : List EtcdKv) (k : GoString) : Prop := ∃ x ∈ kvs, x.key = k

/-- What the invariant keeps of the store: only values of the workload's size, and the keys `F` put, but for the fill's. -/
def QuOk (F : List GoString) (kvs : List EtcdKv) : Prop :=
  (∀ x ∈ kvs, quSized x.value) ∧ ∀ k ∈ F, ¬ quFill <+: k → quHas kvs k

/-- The fill's `Delete`. -/
abbrev quDelOp : OpFull := deleteWireOf (opDeleteModel quFill [withPrefixM])

theorem quOk_nil : QuOk [] [] := ⟨by simp, by simp⟩

theorem quHas_put {σ : KVState} {k k' v : GoString} (h : quHas σ.kvs k' ∨ k' = k) :
    quHas (kvOpStep (.put (putKeyOp k v)) σ).kvs k' := by
  unfold quHas
  rw [kvOpStep_putKey_kvs']
  by_cases hk : k' = k
  · subst hk; exact ⟨_, putKvNew_mem _ _ _ _ _, putKvNew_key _ _ _ _ _⟩
  · obtain ⟨x, hx, hxk⟩ := h.resolve_right hk
    exact ⟨x, putKv_keep hx (by rw [hxk]; exact hk), hxk⟩

theorem quOk_put {F : List GoString} {σ : KVState} {k v : GoString} (hv : quSized v) (h : QuOk F σ.kvs) :
    QuOk (F ++ [k]) (kvOpStep (.put (putKeyOp k v)) σ).kvs := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [kvOpStep_putKey_kvs'] at hx
    rcases mem_putKv hx with rfl | hx
    · rw [putKvNew_value]; exact hv
    · exact h.1 x hx
  · intro k' hk' hf
    apply quHas_put
    rcases List.mem_append.1 hk' with hk' | hk'
    · exact Or.inl (h.2 k' hk' hf)
    · exact Or.inr (by simpa using hk')

/-- The keys of a prefix's range are the prefix's. -/
theorem inRange_pfx (p k : GoString) (hp : p ≠ []) :
    inRange p (prefixRangeEnd p) k = decide (p <+: k) := by
  have := concurrency.inRange_prefix p k hp
  by_cases hv : p <+: k
  · rw [this.2 hv]; simp [hv]
  · simp only [hv, decide_false]
    cases h' : inRange p (prefixRangeEnd p) k
    · rfl
    · exact absurd (this.1 h') hv

theorem quDelOp_key : quDelOp.key = quFill := by
  simp [deleteWireOf, opDeleteModel, opFold, withPrefixM, OpFull.deleteInit, OpFull.newOp, OpModel.zero]

theorem quDelOp_end : quDelOp.base.rangeEnd = prefixRangeEnd quFill := by
  simp [deleteWireOf, opDeleteModel, opFold, withPrefixM, OpFull.deleteInit, OpFull.newOp, OpModel.zero]

theorem quDel_range (s : List EtcdKv) : rangeIn s quDelOp = s.filter (fun v => decide (quFill <+: v.key)) := by
  unfold rangeIn
  rw [quDelOp_key, quDelOp_end]
  apply List.filter_congr
  intro v _
  exact inRange_pfx quFill v.key (by decide)

/-- The keys under `p` of the store. -/
abbrev quSel (p : GoString) (σ : KVState) : List EtcdKv := σ.kvs.filter (fun v => decide (p <+: v.key))

/-- **The fill's `Delete`**: one revision if there is a key, none otherwise; the store extends the start's; the fill's
keys gone, the others there. -/
theorem quDel_step (σ : KVState) :
    (kvOpStep (.deleteRange quDelOp) σ).compacted = σ.compacted ∧
    (kvOpStep (.deleteRange quDelOp) σ).base = σ.base ∧
    σ.changes <+: (kvOpStep (.deleteRange quDelOp) σ).changes ∧
    (kvOpStep (.deleteRange quDelOp) σ).rev = (if quSel quFill σ = [] then σ.rev else σ.rev + 1) ∧
    (kvOpStep (.deleteRange quDelOp) σ).kvs = σ.kvs.filter (fun v => ! decide (quFill <+: v.key)) := by
  have hr := quDel_range σ.kvs
  have hstep : kvOpStep (.deleteRange quDelOp) σ = σ.commit (txn.delChanges σ.kvs quDelOp) := rfl
  have hkv : (kvOpStep (.deleteRange quDelOp) σ).kvs = σ.kvs.filter (fun v => ! decide (quFill <+: v.key)) := by
    by_cases hn : txn.delChanges σ.kvs quDelOp = []
    · rw [hstep, hn, KVState.commit_nil]
      unfold txn.delChanges at hn
      rw [hr, List.map_eq_nil_iff, List.filter_eq_nil_iff] at hn
      symm
      rw [List.filter_eq_self]
      intro v hv
      simpa using hn v hv
    rw [hstep, KVState.commit_kvs _ _ hn, txn.applyChanges_delChanges]
    apply List.filter_congr
    intro v _
    rw [quDelOp_key, quDelOp_end, inRange_pfx quFill v.key (by decide)]
  have hc : txn.delChanges σ.kvs quDelOp = [] ↔ quSel quFill σ = [] := by
    unfold txn.delChanges; rw [hr, List.map_eq_nil_iff]
  refine ⟨?_, ?_, ?_, ?_, hkv⟩
  · rw [hstep]; unfold KVState.commit; split <;> rfl
  · rw [hstep]; unfold KVState.commit; split <;> rfl
  · rw [hstep]; unfold KVState.commit; split
    · exact List.prefix_rfl
    · exact List.prefix_append _ _
  · rw [hstep]
    by_cases h : quSel quFill σ = []
    · rw [hc.2 h, KVState.commit_nil, if_pos h]
    · rw [KVState.commit_rev σ _ (fun hn => h (hc.1 hn)), if_neg h]

theorem quDel_ext {σ₀ σ : KVState} (h : KVExt σ₀ σ) : KVExt σ₀ (kvOpStep (.deleteRange quDelOp) σ) := by
  obtain ⟨h1, h2, h3, -, -⟩ := quDel_step σ
  exact ⟨h1.trans h.1, h2.trans h.2.1, h.2.2.trans h3⟩

theorem quOk_del {F : List GoString} {σ : KVState} (h : QuOk F σ.kvs) :
    QuOk F (kvOpStep (.deleteRange quDelOp) σ).kvs := by
  rw [(quDel_step σ).2.2.2.2]
  refine ⟨fun x hx => h.1 x (List.mem_filter.1 hx).1, fun k hk hf => ?_⟩
  obtain ⟨x, hx, hxk⟩ := h.2 k hk hf
  exact ⟨x, List.mem_filter.2 ⟨hx, by rw [hxk]; simp [hf]⟩, hxk⟩

/-- After it the fill is empty. -/
theorem quDel_empty (σ : KVState) : quSel quFill (kvOpStep (.deleteRange quDelOp) σ) = [] := by
  unfold quSel
  rw [(quDel_step σ).2.2.2.2, List.filter_filter, List.filter_eq_nil_iff]
  intro v _
  simp

/-- Two extensions of the start with the same changes hold the same key-values at the same revision. -/
theorem KVExt.same {σ₀ σ1 σ2 : KVState} (h1 : KVExt σ₀ σ1) (h2 : KVExt σ₀ σ2) (h : σ1.changes = σ2.changes) :
    σ1.rev = σ2.rev ∧ σ1.kvs = σ2.kvs := by
  have hr : σ1.rev = σ2.rev := by rw [h1.rev_eq, h2.rev_eq, h]
  refine ⟨hr, ?_⟩
  unfold KVState.kvs KVState.store
  rw [← hr, KVExt.at_eq h1 h2 (h ▸ List.prefix_rfl) σ1.rev (Nat.le_refl _)]

end pure

/-! ## The invariant -/

/-- The workload's ghost names. -/
structure QuNames where
  /-- the right to step the store (`quotaShare`'s) -/
  s : GName
  /-- the store's changes -/
  h : GName
  /-- the keys put -/
  f : GName
  /-- the store while the alarm is on, half the workload's -/
  c : GName
  /-- the workload's thread, before it recovers -/
  t : GName
  /-- the phase -/
  p : GName

/-- The namespace of the workload's invariant. -/
def quN : Namespace := nroot .@ "quota_work"

theorem quN_mask : (↑quN : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvN :=
  Perennial.mask_ndot_ne2 nroot _ _ _ (by decide) (by decide)

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- The invariant's phase (see the file header), at the store `σ` and the keys put `F`. -/
def quPhase (γk : KVNames) (g : QuNames) (σ : KVState) (F : List GoString) : IProp GF :=
  iprop((monoNatAuthOwn g.p 1 0 ∗ disarmPend γk ∗ ⌜∀ k ∈ F, quHas σ.kvs k⌝) ∨
    (monoNatAuthOwn g.p 1 1 ∗ disarmPend γk ∗ ghostVar g.c (1 : Qp).half σ ∗
      ∃ r : Nat, alarmListed γk r ∗ ⌜r ≤ σ.rev⌝) ∨
    (monoNatAuthOwn g.p 1 2 ∗ (disarmPend γk ∨ disarmSent γk) ∗ ghostVar g.t 1 ()))

instance alarmListed_timeless' (γk : KVNames) (r : Nat) : Timeless (alarmListed (GF := GF) γk r) := by
  unfold alarmListed; infer_instance

instance quPhase_timeless (γk : KVNames) (g : QuNames) (σ : KVState) (F : List GoString) :
    Timeless (quPhase (GF := GF) γk g σ F) := by
  unfold quPhase; infer_instance

/-- What the invariant holds at the store `σ`, but its phase. -/
def quStore (g : QuNames) (σ₀ σ : KVState) (F : List GoString) : IProp GF :=
  iprop(ghostVar g.s (1 : Qp).half σ ∗ monoListAuthOwn g.h 1 σ.changes ∗ monoListAuthOwn g.f 1 F ∗
    ⌜KVExt σ₀ σ ∧ QuOk F σ.kvs⌝)

instance quStore_timeless (g : QuNames) (σ₀ σ : KVState) (F : List GoString) :
    Timeless (quStore (GF := GF) g σ₀ σ F) := by
  unfold quStore; infer_instance

/-- **The workload's invariant** (persistent; see the file header). -/
def quInv (γk : KVNames) (g : QuNames) (σ₀ : KVState) : IProp GF :=
  iprop(kvHalfAt (Gg := hG.goose_globalGS) γk g.s ∗
    inv quN iprop(∃ (σ : KVState) (F : List GoString), quStore g σ₀ σ F ∗ quPhase γk g σ F))

instance quInv_persistent (γk : KVNames) (g : QuNames) (σ₀ : KVState) : Persistent (quInv (GF := GF) γk g σ₀) := by
  unfold quInv; infer_instance

/-- **The key `k` was put** (persistent). -/
def quFired (g : QuNames) (k : GoString) : IProp GF := iprop(∃ l : List GoString, monoListLbOwn g.f l ∗ ⌜k ∈ l⌝)

instance quFired_persistent (g : QuNames) (k : GoString) : Persistent (quFired (GF := GF) g k) := by
  unfold quFired; infer_instance

/-- **What a successful write of `k` begun in phase `b` learns** (persistent): the key was put, and one begun once the alarm
was listed fired only once the workload was recovering. -/
def quPutQ (g : QuNames) (b : Nat) (k : GoString) : IProp GF :=
  iprop(quFired g k ∗ (⌜1 ≤ b⌝ → monoNatLbOwn g.p 2))

instance quPutQ_persistent (g : QuNames) (b : Nat) (k : GoString) : Persistent (quPutQ (GF := GF) g b k) := by
  unfold quPutQ; infer_instance

/-- **What the workload's thread holds while the alarm is on**: the store is `σ`. -/
def quFrozen (g : QuNames) (σ : KVState) : IProp GF :=
  iprop(ghostVar g.c (1 : Qp).half σ ∗ ghostVar g.t 1 () ∗ monoNatLbOwn g.p 1)

/-- The invariant, from the share: the filling phase, whose tokens the workload's thread holds. -/
theorem quInv_alloc (γk : KVNames) (γs : GName) (σ₀ : KVState) (h0 : σ₀.kvs = []) :
    kvHalfAt (GF := GF) (Gg := hG.goose_globalGS) γk γs ∗ ghostVar γs (1 : Qp).half σ₀ ∗ disarmPend γk ⊢ |={⊤}=>
      ∃ g : QuNames, quInv γk g σ₀ ∗ ghostVar g.c 1 σ₀ ∗ ghostVar g.t 1 () ∗ monoNatLbOwn g.p 0 := by
  iintro ⟨#Hh, Hs, Hd⟩
  imod (mono_list_own_alloc (GF := GF) σ₀.changes) with ⟨%γh, Hch, -⟩
  imod (mono_list_own_alloc (GF := GF) ([] : List GoString)) with ⟨%γf, Hf, -⟩
  imod (ghostVar_alloc (GF := GF) σ₀) with ⟨%γc, Hc⟩
  imod (ghostVar_alloc (GF := GF) ()) with ⟨%γt, Ht⟩
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%γp, Hp, #Hlb⟩
  imod inv_alloc quN ⊤ iprop(∃ (σ : KVState) (F : List GoString),
      quStore (GF := GF) ⟨γs, γh, γf, γc, γt, γp⟩ σ₀ σ F ∗ quPhase γk ⟨γs, γh, γf, γc, γt, γp⟩ σ F)
      $$ [Hs Hd Hch Hf Hp] with #Hi
  · inext
    iexists σ₀, []
    iunfold quStore, quPhase
    iframe Hs Hch Hf
    isplitl []
    · ipureintro
      exact ⟨⟨rfl, rfl, List.prefix_rfl⟩, by rw [h0]; exact quOk_nil⟩
    ileft
    iframe Hp Hd
    ipureintro; simp
  imodintro
  iexists ⟨γs, γh, γf, γc, γt, γp⟩
  iunfold quInv
  iframe Hc Ht
  iframe #

/-! ## The updates -/

/-- **A write's update** (`Put`, or a transaction whose step is the put's), fired at most once: refused in phase `1`. -/
theorem quWriteAu (γk : KVNames) (g : QuNames) (σ₀ : KVState) (b : Nat) (op : KVOp) (k v : GoString)
    (hstep : ∀ σ, kvOpStep op σ = kvOpStep (.put (putKeyOp k v)) σ) (hc : kvOpCosts op = true) (hv : quSized v) :
    quInv (GF := GF) γk g σ₀ ∗ monoNatLbOwn g.p b ⊢ kvOpAu1S γk op (fun _ => quPutQ g b k) := by
  have Hm := quN_mask
  have Hm2 : (↑kvHalfN : CoPset) ⊆ ((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑quN := kvHalfN_mask_ne "quota_work" (by decide)
  iintro ⟨#Hi, #Hb⟩
  iunfold quInv at Hi
  icases Hi with ⟨#Hh, #Hinv⟩
  unfold kvOpAu1S kvAu1G
  iauintro
  unfold atomic_acc
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ, %F, Hst, Hph⟩
  iunfold quStore at Hst
  icases Hst with ⟨Hs, Hch, Hf, %Hok⟩
  imod (kvHalfAt_accH γk g.s σ _ Hm2) $$ [Hs] with ⟨Hσ, Hback⟩
  · iframe Hs; iframe #
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hclose2 with -
    icases Hback with ⟨Hback, -⟩
    imod Hback $$ Hσ with Hs
    imod Hclose $$ [Hs Hch Hf Hph] with -
    · inext; iexists σ, F; iunfold quStore; iframe; ipureintro; exact Hok
    imodintro
    iempintro
  · iintro ⟨Hσ, -, Htold⟩
    imod Hclose2 with -
    icases Hback with ⟨-, Hback⟩
    imod Hback $$ %op Hσ with Hs
    rw [hstep σ]
    obtain ⟨hh1, hh2, l, hh3⟩ := kvOpStep_putKey_hist k v σ
    imod (monoListAuthOwn_update (GF := GF) (kvOpStep (.put (putKeyOp k v)) σ).changes
      (by rw [hh3]; exact List.prefix_append _ _)) $$ Hch with ⟨Hch, -⟩
    imod (monoListAuthOwn_update_app (GF := GF) [k]) $$ Hf with ⟨Hf, #HlbF⟩
    have hrev := putKey_rev k v σ
    iunfold quPhase at Hph
    icases Hph with (⟨Hp, Hd, %HF⟩ | ⟨Hp, Hd, -, %r, Hal, %hr⟩ | ⟨Hp, Hrest⟩)
    · ihave %hb := monoNatLbOwn_valid g.p 1 0 b $$ Hp Hb
      imod Hclose $$ [Hs Hch Hf Hp Hd] with -
      · inext; iexists _, (F ++ [k]); iunfold quStore, quPhase; iframe Hs Hch Hf
        isplitl []
        · ipureintro; exact ⟨KVExt_putKey k v Hok.1, quOk_put hv Hok.2⟩
        ileft
        iframe Hp Hd
        ipureintro
        intro k' hk'
        apply quHas_put
        rcases List.mem_append.1 hk' with hk' | hk'
        · exact Or.inl (HF k' hk')
        · exact Or.inr (by simpa using hk')
      imodintro
      iunfold quPutQ
      isplitl []
      · iunfold quFired
        iexists (F ++ [k]); iframe HlbF; ipureintro; simp
      iintro %h; exfalso; omega
    · iexfalso
      iapply (alarmListed_noWrite γk op σ r hc (by rw [hstep σ, hrev]; omega) hr) $$ Hal Hd Htold
    · ihave #Hp2 := monoNatLbOwn_get g.p 1 2 $$ Hp
      imod Hclose $$ [Hs Hch Hf Hp Hrest] with -
      · inext; iexists _, (F ++ [k]); iunfold quStore, quPhase; iframe Hs Hch Hf
        isplitl []
        · ipureintro; exact ⟨KVExt_putKey k v Hok.1, quOk_put hv Hok.2⟩
        iright; iright
        iframe
      imodintro
      iunfold quPutQ
      isplitl []
      · iunfold quFired
        iexists (F ++ [k]); iframe HlbF; ipureintro; simp
      iintro -; iexact Hp2

/-- What a `Delete` of the fill learns (persistent part): the history after it. -/
def quDelLb (g : QuNames) (σ₀ σ : KVState) : IProp GF :=
  iprop(monoListLbOwn g.h (kvOpStep (.deleteRange quDelOp) σ).changes ∗ ⌜KVExt σ₀ σ⌝)

instance quDelLb_persistent (g : QuNames) (σ₀ σ : KVState) : Persistent (quDelLb (GF := GF) g σ₀ σ) := by
  unfold quDelLb; infer_instance

/-- What the `Delete` that found the store frozen at `σ1` learns: it fired there, or once the workload was recovering. -/
def quDelQ (g : QuNames) (σ₀ σ1 σ : KVState) : IProp GF :=
  iprop(quDelLb g σ₀ σ ∗
    ((⌜σ = σ1⌝ ∗ ghostVar g.c (1 : Qp).half (kvOpStep (.deleteRange quDelOp) σ1)) ∨ monoNatLbOwn g.p 2))

/-- **The fill's `Delete`'s update**, while the store is frozen (`some σ1`, with the workload's half of it), or once the
workload is recovering (`none`). -/
theorem quDelAu (γk : KVNames) (g : QuNames) (σ₀ : KVState) (o : Option KVState) :
    quInv (GF := GF) γk g σ₀ ∗ monoNatLbOwn g.p (if o.isSome then 1 else 2) ∗
        (match o with | some σ1 => ghostVar g.c (1 : Qp).half σ1 | none => iprop(True)) ⊢
      kvOpAu1 γk (.deleteRange quDelOp)
        (fun σ => match o with | some σ1 => quDelQ g σ₀ σ1 σ | none => quDelLb g σ₀ σ) := by
  have Hm := quN_mask
  have Hm2 : (↑kvHalfN : CoPset) ⊆ ((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑quN := kvHalfN_mask_ne "quota_work" (by decide)
  iintro ⟨#Hi, #Hb, Ho⟩
  iunfold quInv at Hi
  icases Hi with ⟨#Hh, #Hinv⟩
  unfold kvOpAu1 kvAu1
  iauintro
  unfold atomic_acc
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ, %F, Hst, Hph⟩
  iunfold quStore at Hst
  icases Hst with ⟨Hs, Hch, Hf, %Hok⟩
  imod (kvHalfAt_accH γk g.s σ _ Hm2) $$ [Hs] with ⟨Hσ, Hback⟩
  · iframe Hs; iframe #
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hclose2 with -
    icases Hback with ⟨Hback, -⟩
    imod Hback $$ Hσ with Hs
    imod Hclose $$ [Hs Hch Hf Hph] with -
    · inext; iexists σ, F; iunfold quStore; iframe; ipureintro; exact Hok
    imodintro
    iframe Ho
  · iintro ⟨Hσ, -⟩
    imod Hclose2 with -
    icases Hback with ⟨-, Hback⟩
    imod Hback $$ %(KVOp.deleteRange quDelOp) Hσ with Hs
    obtain ⟨-, -, hpre, hrev, -⟩ := quDel_step σ
    imod (monoListAuthOwn_update (GF := GF) _ hpre) $$ Hch with ⟨Hch, #Hlb⟩
    have hok' : KVExt σ₀ (kvOpStep (.deleteRange quDelOp) σ) ∧ QuOk F (kvOpStep (.deleteRange quDelOp) σ).kvs :=
      ⟨quDel_ext Hok.1, quOk_del Hok.2⟩
    have hge : σ.rev ≤ (kvOpStep (.deleteRange quDelOp) σ).rev := by rw [hrev]; split <;> omega
    ihave #Hdl : quDelLb g σ₀ σ $$ []
    · iunfold quDelLb; iframe Hlb; ipureintro; exact Hok.1
    iunfold quPhase at Hph
    icases Hph with (⟨Hp, Hd, %HF⟩ | ⟨Hp, Hd, Hc, %r, Hal, %hr⟩ | ⟨Hp, Hrest⟩)
    · ihave %hb := monoNatLbOwn_valid g.p 1 0 _ $$ Hp Hb
      exfalso
      have := hb.2
      split at this <;> omega
    · cases o with
      | none =>
        ihave %hb := monoNatLbOwn_valid g.p 1 1 _ $$ Hp Hb
        exfalso
        have := hb.2
        simp at this
      | some σ1 =>
        isimp only at Ho
        ihave %he := ghostVar_agree g.c σ _ σ1 _ $$ Hc Ho
        subst he
        imod (ghostVar_update_halves (GF := GF) (kvOpStep (.deleteRange quDelOp) σ) g.c σ σ) $$ Hc Ho with ⟨Hc, Ho⟩
        imod Hclose $$ [Hs Hch Hf Hp Hd Hc Hal] with -
        · inext; iexists _, F; iunfold quStore, quPhase; iframe Hs Hch Hf
          isplitl []
          · ipureintro; exact hok'
          iright; ileft
          iframe Hp Hd Hc
          iexists r
          iframe Hal
          ipureintro; omega
        imodintro
        isimp only
        iunfold quDelQ
        iframe Hdl
        ileft
        iframe Ho
        ipureintro; rfl
    · ihave #Hp2 := monoNatLbOwn_get g.p 1 2 $$ Hp
      imod Hclose $$ [Hs Hch Hf Hp Hrest] with -
      · inext; iexists _, F; iunfold quStore, quPhase; iframe Hs Hch Hf
        isplitl []
        · ipureintro; exact hok'
        iright; iright
        iframe
      imodintro
      cases o with
      | none => isimp only; iexact Hdl
      | some σ1 =>
        isimp only
        iunfold quDelQ
        iframe Hdl
        iright; iexact Hp2

/-- What a read learns, begun at the history `l0`: a state whose history extends `l0`, and `l0'`. -/
def quReadQ (g : QuNames) (σ₀ : KVState) (l0 : List (List mvcc.Change)) (ks : List GoString) (σ : KVState) : IProp GF :=
  iprop(monoListLbOwn g.h σ.changes ∗ ⌜l0 <+: σ.changes ∧ KVExt σ₀ σ ∧ (∀ x ∈ σ.kvs, quSized x.value) ∧
    ∀ k ∈ ks, ¬ quFill <+: k → quHas σ.kvs k⌝)

instance quReadQ_persistent (g : QuNames) (σ₀ : KVState) (l0 : List (List mvcc.Change)) (ks : List GoString)
    (σ : KVState) : Persistent (quReadQ (GF := GF) g σ₀ l0 ks σ) := by
  unfold quReadQ; infer_instance

/-- **A read's update**, after the keys `ks` were put. -/
theorem quReadAu (γk : KVNames) (g : QuNames) (σ₀ : KVState) (l0 : List (List mvcc.Change)) (ks : List GoString) :
    quInv (GF := GF) γk g σ₀ ∗ monoListLbOwn g.h l0 ∗ ([∗list] k ∈ ks, quFired g k) ⊢
      kvReadAu γk (quReadQ g σ₀ l0 ks) := by
  have Hm := quN_mask
  have Hm2 : (↑kvHalfN : CoPset) ⊆ ((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑quN := kvHalfN_mask_ne "quota_work" (by decide)
  iintro ⟨#Hi, #Hl0, #Hks⟩
  iunfold quInv at Hi
  icases Hi with ⟨#Hh, #Hinv⟩
  unfold kvReadAu kvAu
  imodintro
  iauintro
  unfold atomic_acc
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ, %F, Hst, Hph⟩
  iunfold quStore at Hst
  icases Hst with ⟨Hs, Hch, Hf, %Hok⟩
  ihave #Hlb := monoListLbOwn_get g.h 1 σ.changes $$ Hch
  ihave %hl0 := mono_list_auth_lb_valid (GF := GF) g.h 1 σ.changes l0 $$ Hch Hl0
  ihave %hks : ⌜∀ k ∈ ks, k ∈ F⌝ $$ [Hf]
  · iintro %k %hk
    ihave Hk := BigSepL.bigSepL_mem hk $$ Hks
    iunfold quFired at Hk
    icases Hk with ⟨%l, Hl, %hl⟩
    ihave %hp := mono_list_auth_lb_valid (GF := GF) g.f 1 F l $$ Hf Hl
    ipureintro; exact hp.2.subset hl
  ihave #HQ : quReadQ g σ₀ l0 ks σ $$ []
  · iunfold quReadQ
    iframe Hlb
    ipureintro
    exact ⟨hl0.2, Hok.1, Hok.2.1, fun k hk hf => Hok.2.2 k (hks k hk) hf⟩
  imod (kvHalfAt_accH γk g.s σ _ Hm2) $$ [Hs] with ⟨Hσ, Hback⟩
  · iframe Hs; iframe #
  icases Hback with ⟨Hback, -⟩
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hclose2 with -
    imod Hback $$ Hσ with Hs
    imod Hclose $$ [Hs Hch Hf Hph] with -
    · inext; iexists σ, F; iunfold quStore; iframe; ipureintro; exact Hok
    imodintro
    itrivial
  · iintro ⟨Hσ, -⟩
    imod Hclose2 with -
    imod Hback $$ Hσ with Hs
    imod Hclose $$ [Hs Hch Hf Hph] with -
    · inext; iexists σ, F; iunfold quStore; iframe; ipureintro; exact Hok
    imodintro
    iintro !>
    iexact HQ

/-! ## The workload's own steps -/

/-- **The alarm is listed**: from here on the store is frozen, with every key put in it. -/
theorem quArm (γr : ServerRaftNames) (γk : KVNames) (g : QuNames) (σ₀ σc : KVState) (r : Nat) (ks : List GoString) :
    kvInv (GF := GF) γr γk ∗ quInv γk g σ₀ ∗ alarmListed γk r ∗ ([∗list] k ∈ ks, quFired g k) ∗
        ghostVar g.c 1 σc ∗ ghostVar g.t 1 () ⊢ |={⊤}=>
      ∃ σ : KVState, quFrozen g σ ∗ ⌜∀ k ∈ ks, quHas σ.kvs k⌝ := by
  have Hm2 : (↑kvHalfN : CoPset) ⊆ (⊤ : CoPset) \ ↑quN := fun p hp =>
    (kvHalfN_mask_ne "quota_work" (by decide) p hp) |> fun h => by
      rw [Std.LawfulSet.mem_diff] at h ⊢
      exact ⟨CoPset.mem_full, h.2⟩
  have Hm3 : (↑kvN : CoPset) ⊆ ((⊤ : CoPset) \ ↑quN) \ ↑kvHalfN := by
    intro p hp
    rw [Std.LawfulSet.mem_diff, Std.LawfulSet.mem_diff]
    refine ⟨⟨CoPset.mem_full, fun h => ?_⟩, fun h => ?_⟩
    · have := quN_mask p h; rw [Std.LawfulSet.mem_diff] at this; exact this.2 hp
    · have := kvHalfN_mask p h; rw [Std.LawfulSet.mem_diff] at this; exact this.2 hp
  iintro ⟨#Hkv, #Hi, #Hal, #Hks, Hc, Ht⟩
  iunfold quInv at Hi
  icases Hi with ⟨#Hh, #Hinv⟩
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ, %F, Hst, Hph⟩
  iunfold quStore at Hst
  icases Hst with ⟨Hs, Hch, Hf, %Hok⟩
  imod (kvHalfAt_accH γk g.s σ _ Hm2) $$ [Hs] with ⟨Hσ, Hback⟩
  · iframe Hs; iframe #
  icases Hback with ⟨Hback, -⟩
  ihave #Hpast : (∃ σa : KVState, kvPast γk σa ∗ ⌜σa.rev = r⌝) $$ []
  · iunfold alarmListed at Hal
    icases Hal with ⟨%L₀, Hl, %h⟩
    iexists kvModelSt γk L₀
    isplitl []
    · iunfold kvPast
      iexists kvModel γk L₀, kvLeases γk L₀
      isplitl []
      · iunfold kvPastLog; iexists L₀; iframe Hl; ipureintro; rfl
      ipureintro; rfl
    ipureintro; exact h.2
  icases Hpast with ⟨%σa, Hpa, %hσa⟩
  imod (kvPast_leM γr γk _ Hm3 σa σ) $$ Hkv Hpa Hσ with ⟨Hσ, %hle⟩
  have hr : r ≤ σ.rev := by
    rw [← hσa]; unfold KVState.rev; rw [hle.1]; have := hle.2.2.length_le; omega
  imod Hback $$ Hσ with Hs
  ihave %hks : ⌜∀ k ∈ ks, k ∈ F⌝ $$ [Hf]
  · iintro %k %hk
    ihave Hk := BigSepL.bigSepL_mem hk $$ Hks
    iunfold quFired at Hk
    icases Hk with ⟨%l, Hl, %hl⟩
    ihave %hp := mono_list_auth_lb_valid (GF := GF) g.f 1 F l $$ Hf Hl
    ipureintro; exact hp.2.subset hl
  iunfold quPhase at Hph
  icases Hph with (⟨Hp, Hd, %HF⟩ | ⟨-, -, Hc', -⟩ | ⟨-, -, Ht'⟩)
  · imod (mono_nat_own_update (GF := GF) 1 (Nat.zero_le _)) $$ Hp with ⟨Hp, #Hp1⟩
    imod (ghostVar_update (GF := GF) σ) $$ Hc with Hc
    icases (ghostVar_split_half (GF := GF) g.c 1 σ).1 $$ Hc with ⟨Hc, Hc'⟩
    imod Hclose $$ [Hs Hch Hf Hp Hd Hc'] with -
    · inext; iexists σ, F; iunfold quStore, quPhase; iframe Hs Hch Hf
      isplitl []
      · ipureintro; exact Hok
      iright; ileft
      iframe Hp Hd Hc'
      iexists r
      iframe Hal
      ipureintro; exact hr
    imodintro
    iexists σ
    iunfold quFrozen
    iframe Hc Ht Hp1
    ipureintro; exact fun k hk => HF k (hks k hk)
  · ihave %h := ghostVar_valid_2 g.c _ _ _ _ $$ Hc Hc'
    exfalso
    have h1 := h.1
    rw [Qp.le_iff] at h1
    simp only [Qp.val_add, Qp.val_half, Qp.val_one] at h1
    grind
  · ihave %h := ghostVar_valid_2 g.t _ _ _ _ $$ Ht Ht'
    exfalso
    have h1 := h.1
    rw [Qp.le_iff, Qp.val_add, Qp.val_one] at h1
    grind

/-- **What the frozen store's holder knows of it**: its history, which every read's is a prefix of. -/
theorem quFrozen_acc (γk : KVNames) (g : QuNames) (σ₀ σ : KVState) (l : List (List mvcc.Change)) :
    quInv (GF := GF) γk g σ₀ ∗ quFrozen g σ ∗ monoListLbOwn g.h l ⊢ |={⊤}=>
      quFrozen g σ ∗ monoListLbOwn g.h σ.changes ∗ ⌜l <+: σ.changes ∧ KVExt σ₀ σ ∧ ∀ x ∈ σ.kvs, quSized x.value⌝ := by
  iintro ⟨#Hi, Hz, #Hl⟩
  iunfold quInv at Hi
  icases Hi with ⟨#Hh, #Hinv⟩
  iunfold quFrozen at Hz
  icases Hz with ⟨Hc, Ht, #Hp1⟩
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ', %F, Hst, Hph⟩
  iunfold quStore at Hst
  icases Hst with ⟨Hs, Hch, Hf, %Hok⟩
  iunfold quPhase at Hph
  icases Hph with (⟨Hp, -⟩ | ⟨Hp, Hd, Hc', Hal⟩ | ⟨-, -, Ht'⟩)
  · ihave %hb := monoNatLbOwn_valid g.p 1 0 1 $$ Hp Hp1
    exfalso; omega
  · ihave %he := ghostVar_agree g.c σ _ σ' _ $$ Hc Hc'
    subst he
    ihave #Hlb := monoListLbOwn_get g.h 1 σ.changes $$ Hch
    ihave %hl := mono_list_auth_lb_valid (GF := GF) g.h 1 σ.changes l $$ Hch Hl
    imod Hclose $$ [Hs Hch Hf Hp Hd Hc' Hal] with -
    · inext; iexists σ, F; iunfold quStore, quPhase; iframe Hs Hch Hf
      isplitl []
      · ipureintro; exact Hok
      iright; ileft
      iframe
    imodintro
    iunfold quFrozen
    iframe Hc Ht Hp1 Hlb
    ipureintro; exact ⟨hl.2, Hok.1, Hok.2.1⟩
  · ihave %h := ghostVar_valid_2 g.t _ _ _ _ $$ Ht Ht'
    exfalso
    have h1 := h.1
    rw [Qp.le_iff, Qp.val_add, Qp.val_one] at h1
    grind

/-- **No write begun while the alarm was on has fired before the workload recovers.** -/
theorem quPhase_absurd (γk : KVNames) (g : QuNames) (σ₀ : KVState) :
    quInv (GF := GF) γk g σ₀ ∗ ghostVar g.t 1 () ∗ monoNatLbOwn g.p 2 ⊢ |={⊤}=> False := by
  iintro ⟨#Hi, Ht, #Hp2⟩
  iunfold quInv at Hi
  icases Hi with ⟨#Hh, #Hinv⟩
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ', %F, -, Hph⟩
  iunfold quPhase at Hph
  icases Hph with (⟨Hp, -⟩ | ⟨Hp, -⟩ | ⟨-, -, Ht'⟩)
  · ihave %hb := monoNatLbOwn_valid g.p 1 0 2 $$ Hp Hp2
    exfalso; omega
  · ihave %hb := monoNatLbOwn_valid g.p 1 1 2 $$ Hp Hp2
    exfalso; omega
  · ihave %h := ghostVar_valid_2 g.t _ _ _ _ $$ Ht Ht'
    exfalso
    have h1 := h.1
    rw [Qp.le_iff, Qp.val_add, Qp.val_one] at h1
    grind

/-- **The workload recovers**: it may disarm. -/
theorem quRecover (γk : KVNames) (g : QuNames) (σ₀ : KVState) :
    quInv (GF := GF) γk g σ₀ ∗ ghostVar g.t 1 () ∗ monoNatLbOwn g.p 1 ⊢ |={⊤}=> monoNatLbOwn g.p 2 := by
  iintro ⟨#Hi, Ht, #Hp1⟩
  iunfold quInv at Hi
  icases Hi with ⟨#Hh, #Hinv⟩
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ', %F, Hst, Hph⟩
  iunfold quPhase at Hph
  icases Hph with (⟨Hp, -⟩ | ⟨Hp, Hd, -⟩ | ⟨-, -, Ht'⟩)
  · ihave %hb := monoNatLbOwn_valid g.p 1 0 1 $$ Hp Hp1
    exfalso; omega
  · imod (mono_nat_own_update (GF := GF) 2 (by omega)) $$ Hp with ⟨Hp, #Hp2⟩
    imod Hclose $$ [Hst Hp Hd Ht] with -
    · inext; iexists σ', F; iframe Hst; iunfold quPhase
      iright; iright
      iframe Hp Ht
      ileft; iexact Hd
    imodintro
    iexact Hp2
  · ihave %h := ghostVar_valid_2 g.t _ _ _ _ $$ Ht Ht'
    exfalso
    have h1 := h.1
    rw [Qp.le_iff, Qp.val_add, Qp.val_one] at h1
    grind

/-- **The right to disarm, spent** (once recovering). -/
theorem quDisarm (γk : KVNames) (g : QuNames) (σ₀ : KVState) :
    quInv (GF := GF) γk g σ₀ ∗ monoNatLbOwn g.p 2 ⊢ |={⊤}=> disarmSent γk := by
  iintro ⟨#Hi, #Hp2⟩
  iunfold quInv at Hi
  icases Hi with ⟨#Hh, #Hinv⟩
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ', %F, Hst, Hph⟩
  iunfold quPhase at Hph
  icases Hph with (⟨Hp, -⟩ | ⟨Hp, -⟩ | ⟨Hp, Hd, Ht⟩)
  · ihave %hb := monoNatLbOwn_valid g.p 1 0 2 $$ Hp Hp2
    exfalso; omega
  · ihave %hb := monoNatLbOwn_valid g.p 1 1 2 $$ Hp Hp2
    exfalso; omega
  · ihave >#Hd : |==> disarmSent γk $$ [Hd]
    · icases Hd with (Hd | Hd)
      · iapply disarmPend_spend γk $$ Hd
      · imodintro; iexact Hd
    imod Hclose $$ [Hst Hp Ht] with -
    · inext; iexists σ', F; iframe Hst; iunfold quPhase
      iright; iright
      iframe Hp Ht
      iright; iexact Hd
    imodintro
    iexact Hd

/-- **The revision of a `Delete` is reached** (what the compaction there needs). -/
theorem quDel_reached (γr : ServerRaftNames) (γk : KVNames) (g : QuNames) (σ₀ σ : KVState) (hσ₀ : KVFresh σ₀) :
    kvInv (GF := GF) γr γk ∗ quInv γk g σ₀ ∗ quDelLb g σ₀ σ ⊢ |={⊤}=>
      kvRevLbZ γk ((kvOpStep (.deleteRange quDelOp) σ).rev : Int) := by
  have Hm2 : (↑kvHalfN : CoPset) ⊆ (⊤ : CoPset) \ ↑quN := fun p hp =>
    (kvHalfN_mask_ne "quota_work" (by decide) p hp) |> fun h => by
      rw [Std.LawfulSet.mem_diff] at h ⊢
      exact ⟨CoPset.mem_full, h.2⟩
  have Hm3 : (↑kvN : CoPset) ⊆ ((⊤ : CoPset) \ ↑quN) \ ↑kvHalfN := by
    intro p hp
    rw [Std.LawfulSet.mem_diff, Std.LawfulSet.mem_diff]
    refine ⟨⟨CoPset.mem_full, fun h => ?_⟩, fun h => ?_⟩
    · have := quN_mask p h; rw [Std.LawfulSet.mem_diff] at this; exact this.2 hp
    · have := kvHalfN_mask p h; rw [Std.LawfulSet.mem_diff] at this; exact this.2 hp
  iintro ⟨#Hkv, #Hi, #Hdl⟩
  iunfold quDelLb at Hdl
  icases Hdl with ⟨Hl, %hext⟩
  iunfold quInv at Hi
  icases Hi with ⟨#Hh, #Hinv⟩
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ', %F, Hst, Hph⟩
  iunfold quStore at Hst
  icases Hst with ⟨Hs, Hch, Hf, %Hok⟩
  ihave %hl := mono_list_auth_lb_valid (GF := GF) g.h 1 σ'.changes _ $$ Hch Hl
  imod (kvHalfAt_accH γk g.s σ' _ Hm2) $$ [Hs] with ⟨Hσ, Hback⟩
  · iframe Hs; iframe #
  icases Hback with ⟨Hback, -⟩
  imod (kvPast_now γr γk _ Hm3 σ') $$ Hkv Hσ with ⟨Hσ, #Hpast⟩
  imod Hback $$ Hσ with Hs
  imod Hclose $$ [Hs Hch Hf Hph] with -
  · inext; iexists σ', F; iunfold quStore; iframe; ipureintro; exact Hok
  imodintro
  have h1 := (quDel_ext hext).rev_eq
  have h2 := Hok.1.rev_eq
  have h3 := hl.2.length_le
  have h4 : 1 ≤ σ'.rev := Nat.le_trans hσ₀.2.2 Hok.1.rev_le
  iunfold kvPast at Hpast
  icases Hpast with ⟨%log, %lt, Hlog, %hs⟩
  iunfold kvPastLog at Hlog
  icases Hlog with ⟨%L₀, HL, %hL⟩
  iunfold kvRevLbZ
  iexists L₀
  iframe HL
  ipureintro
  rw [hL]
  have h5 : σ'.rev = log.length - 1 := by rw [hs, kvStateOf_rev]
  omega

end ghost

end etcd_dist_client
end EtcdGrove
end Perennial
