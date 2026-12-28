/-
**The writing methods' resources, split** (strict M1, 2026-11-05): `mPreW` (the chain's
precondition of a method whose component writes the backend) split into the writer's half (for
`newHeader`), the critical-section contract at the backend `B`'s lock, the backend's write and read
tokens and its tie (what a component's write takes, `Contracts.lean`), the chain's resources and the
rest of the thread's KV resources (`kvRest`); and `mPostW` rebuilt from them. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.WinLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apply

open Iris Iris.BI Iris.ProofMode
open mvcc.api (mvccBackend hookIs mvccLeases)

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **The thread's KV resources but the writer's half and the tie**, at the backend `B`: the
backend's whole share and its hook, the live leases, the auth store's reader resource. -/
def kvRest (E : AEnv GF) (log : mvcc.Log) (B : mvcc.KBReal) : IProp GF :=
  iprop(mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗ token E.γl ∗ hookIs B E.f ∗ leasesLive E (mvcc.stateAfter log) ∗ E.RD)

/-- `mPreW`, split (see the file header). -/
theorem mPreW_split {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (E : AEnv GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (log : mvcc.Log) (Pre Q Post : IProp GF) :
    mPreW E c a info log Pre Q Post BLf ⊢ ∃ (cr : Int) (B : mvcc.KBReal), srvApi.wStQ E.γs E.stq log cr ∗
      srvApi.csContractA (E.Pk B) E.f Pre Q Post (BLf B) ∗ bkWT B ∗ bkRT B ∗ E.BkTie B ∗
      chainRes c a info ∗ kvRest E log B := by
  iintro H
  iunfold mPreW at H
  icases H with ⟨⟨%cr, Hw⟩, Hll, Hrd, Hres, %B, Hbk, Htk, Hhk, Htie, Hwt, Hrt, Hcs⟩
  iexists cr, B
  iframe Hw Hcs Hwt Hrt Htie Hres
  iunfold kvRest
  iframe Hbk Htk Hhk Hll Hrd

/-- The thread's KV resources from the split. -/
theorem kvOwn_of_split (E : AEnv GF) (log : mvcc.Log) (B : mvcc.KBReal) (cr : Int) :
    srvApi.wStQ E.γs E.stq log cr ∗ E.BkTie B ∗ kvRest E log B ⊢ kvOwn E log := by
  iintro ⟨Hw, Htie, Hr⟩
  iunfold kvRest at Hr
  icases Hr with ⟨Hbk, Htk, Hhk, Hll, Hrd⟩
  iunfold kvOwn
  isplitl [Hw]
  · iexists cr; iexact Hw
  isplitl [Hbk Htk Hhk Htie]
  · iunfold kvBk; iexists B; iframe Hbk Htk Hhk Htie
  iframe Hll Hrd

/-- A put's pending changes at the writer's state: none (the key missing for an ignore flag), else
its one change. -/
theorem putPend_cases (o : OpFull) (log : mvcc.Log) (c : Int) :
    (txn.needsPrev o = true ∧ mvcc.findKey o.key (mvcc.stateAfter log) = none ∧
        txn.putPend o (srvApi.stAt log c) = []) ∨
      ((txn.needsPrev o = true → (mvcc.findKey o.key (mvcc.stateAfter log)).isSome) ∧
        txn.putPend o (srvApi.stAt log c) =
          [txn.putChangeOf o (mvcc.findKey o.key (mvcc.stateAfter log))]) := by
  unfold txn.putPend
  simp only [srvApi.stAt]
  by_cases h : txn.needsPrev o = true ∧ mvcc.findKey o.key (mvcc.stateAfter log) = none
  · left; exact ⟨h.1, h.2, by simp [h]⟩
  · right
    refine ⟨fun hn => ?_, by simp [h]⟩
    cases hf : mvcc.findKey o.key (mvcc.stateAfter log) with
    | none => exact absurd ⟨hn, hf⟩ h
    | some _ => rfl

/-- **A put's outcome at its commit** (d6 round (B) B1, (α)): the backend's outcome commits the put's pending changes
at the writer's state (none for an ignore flag's missing key, else its one change). -/
theorem putPend_outcome (rq : IRRModel) (o : OpFull) (log : mvcc.Log) (c : Int)
    (hput : rq.put = some o) (hk : dispatchKind rq = .put) :
    ∃ oc, chainStep backendStep .backend rq log oc ∧
      oc.logAfter log = mvcc.commitLog log (txn.putPend o (srvApi.stAt log c)) := by
  rcases putPend_cases o log c with ⟨hn, hf, hp⟩ | ⟨hn, hp⟩
  · refine ⟨.rejected .backend, ?_, ?_⟩
    · unfold chainStep backendStep; rw [hk]; exact ⟨o, hput, Or.inr (Or.inl ⟨hn, hf, rfl⟩)⟩
    · rw [hp]; simp [Outcome.logAfter, mvcc.commitLog]
  · refine ⟨.applied (log ++ [[txn.putChangeOf o (mvcc.findKey o.key (mvcc.stateAfter log))]]) false, ?_, ?_⟩
    · unfold chainStep backendStep; rw [hk]; exact ⟨o, hput, Or.inr (Or.inr ⟨hn, rfl⟩)⟩
    · rw [hp]; simp [Outcome.logAfter, mvcc.commitLog]

/-- **A put's outcome fact at its commit** (d6 round (B) B2, Finding 10): the lease live (or none) at `L`, the outcome
`putPend_outcome` names is lease-exact at `L`. -/
theorem putPend_closeOk (rq : IRRModel) (o : OpFull) (log : mvcc.Log) (c : Int) (L : List w64)
    (hput : rq.put = some o) (hk : dispatchKind rq = .put) (hl : o.leaseID = W64 0 ∨ o.leaseID ∈ L) :
    closeOk .backend rq log true L (fun _ => True) (mvcc.commitLog log (txn.putPend o (srvApi.stAt log c))) := by
  have hdead : ¬ (o.leaseID ≠ W64 0 ∧ o.leaseID ∉ L) := fun h => hl.elim h.1 h.2
  rcases putPend_cases o log c with ⟨hn, hf, hp⟩ | ⟨hn, hp⟩
  · refine ⟨.rejected .backend, ?_, trivial, fun _ => ?_, ?_⟩
    · unfold chainStep backendStep; rw [hk]; exact ⟨o, hput, Or.inr (Or.inl ⟨hn, hf, rfl⟩)⟩
    · simp only [leaseExactL, hk]
      intro op hop; rw [hput] at hop; cases hop
      exact ⟨fun h => absurd h hdead, fun _ => Or.inr ⟨hn, hf⟩⟩
    · rw [hp]; simp [Outcome.logAfter, mvcc.commitLog]
  · refine ⟨.applied (log ++ [[txn.putChangeOf o (mvcc.findKey o.key (mvcc.stateAfter log))]]) false, ?_,
      trivial, fun _ => ?_, ?_⟩
    · unfold chainStep backendStep; rw [hk]; exact ⟨o, hput, Or.inr (Or.inr ⟨hn, rfl⟩)⟩
    · simp only [leaseExactL, hk]
      intro op hop; rw [hput] at hop; cases hop
      exact ⟨fun h => absurd h hdead, fun h => by cases h⟩
    · rw [hp]; simp [Outcome.logAfter, mvcc.commitLog]

/-- **The KV writer's close at a commit** (d6 round (B) B1; B2 Finding 10): the commit's channel output with the outcome
fact. -/
theorem csCloseK_commit {Ch : KChan GF} {c : Chain} {rq : IRRModel} {log : mvcc.Log} {lg : Bool} {T : List w64}
    {X : Outcome → Prop} {P Post : IProp GF} (x : Ch.X) (pend : List mvcc.Change) (h : closeOk c rq log lg T X (mvcc.commitLog log pend)) :
    (((Ch.I x ∗ ⌜closeOk c rq log lg T X log⌝) ∨ ∃ pend, Ch.O pend x ∗
        ⌜closeOk c rq log lg T X (mvcc.commitLog log pend)⌝) ={⊤}=∗ P ∗ Post) ⊢
      Ch.O pend x ={⊤}=∗ P ∗ Post := by
  iintro Hcl Ho
  iapply Hcl
  iright; iexists pend; iframe Ho; ipureintro; exact h

/-- **The KV writer's close with no commit**: its own input back, with the outcome fact at the log kept. -/
theorem csCloseK_none {Ch : KChan GF} {c : Chain} {rq : IRRModel} {log : mvcc.Log} {lg : Bool} {T : List w64}
    {X : Outcome → Prop} {P Post : IProp GF} (x : Ch.X) (h : closeOk c rq log lg T X log) :
    (((Ch.I x ∗ ⌜closeOk c rq log lg T X log⌝) ∨ ∃ pend, Ch.O pend x ∗
        ⌜closeOk c rq log lg T X (mvcc.commitLog log pend)⌝) ={⊤}=∗ P ∗ Post) ⊢
      Ch.I x ={⊤}=∗ P ∗ Post := by
  iintro Hcl Hx
  iapply Hcl
  ileft; iframe Hx; ipureintro; exact h

/-- **A put's lessor-window target** (auth-lease S4 item 7b, the applier at a window): with the request's lease live
(or none) at the live set `T`, the window's target is the item map after the put's outcome at the writer's state. -/
theorem putWinTgt (w : Option lease.LWin) (rq : IRRModel) (o : OpFull) (log : mvcc.Log) (c : Int) (T : List w64)
    (h : winTgt w rq log T) (hrq : rq.put = some o) (hk : dispatchKind rq = .put)
    (hl : o.leaseID = W64 0 ∨ o.leaseID ∈ T) :
    ∀ (s : Nat) (T' : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64), w = some (s, T') →
      T' = mvcc.leaseItemsOf (mvcc.stateAfter (mvcc.commitLog log (txn.putPend o (srvApi.stAt log c)))) := by
  intro s T' hw
  rcases putPend_cases o log c with ⟨hn, hf, hp⟩ | ⟨hn, hp⟩
  · rw [hp]
    have := h s T' hw (.rejected .backend)
      (by unfold backendStep; rw [hk]; exact ⟨o, hrq, Or.inr (Or.inl ⟨hn, hf, rfl⟩)⟩)
      (by simp only [leaseExactL, hk]; intro op hop; rw [hrq] at hop; cases hop
          exact ⟨fun _ => rfl, fun _ => Or.inr ⟨hn, hf⟩⟩)
    simpa [Outcome.logAfter, mvcc.commitLog] using this
  · rw [hp]
    have := h s T' hw (.applied (log ++ [[txn.putChangeOf o (mvcc.findKey o.key (mvcc.stateAfter log))]]) false)
      (by unfold backendStep; rw [hk]; exact ⟨o, hrq, Or.inr (Or.inr ⟨hn, rfl⟩)⟩)
      (by simp only [leaseExactL, hk]; intro op hop; rw [hrq] at hop; cases hop
          exact ⟨fun h => (hl.elim h.1 h.2).elim, fun h => by cases h⟩)
    simpa [Outcome.logAfter, mvcc.commitLog] using this

/-- **A put that writes moves the items toward the window's target** (item 7b): `putAUW`'s begin premise. -/
theorem putWinMove (w : Option lease.LWin) (rq : IRRModel) (o : OpFull) (log : mvcc.Log) (T : List w64)
    (h : winTgt w rq log T) (hrq : rq.put = some o) (hk : dispatchKind rq = .put)
    (hl : o.leaseID = W64 0 ∨ o.leaseID ∈ T)
    (hn : txn.needsPrev o = true → (mvcc.findKey o.key (mvcc.stateAfter log)).isSome) :
    Perennial.EtcdGrove.lease.winMove w (mvcc.leaseItemsOf (mvcc.stateAfter log))
      (txn.putItemsOf (mvcc.leaseItemsOf (mvcc.stateAfter log)) o) := by
  cases w with
  | none => exact Perennial.EtcdGrove.lease.winMove_none _ _
  | some v =>
    obtain ⟨s, T'⟩ := v
    have ht := h s T' rfl (.applied (log ++ [[txn.putChangeOf o (mvcc.findKey o.key (mvcc.stateAfter log))]]) false)
      (by unfold backendStep; rw [hk]; exact ⟨o, hrq, Or.inr (Or.inr ⟨hn, rfl⟩)⟩)
      (by simp only [leaseExactL, hk]; intro op hop; rw [hrq] at hop; cases hop
          exact ⟨fun h => (hl.elim h.1 h.2).elim, fun h => by cases h⟩)
    simp only [Outcome.logAfter] at ht
    have e1 : mvcc.commitLog log [txn.putChangeOf o (mvcc.findKey o.key (mvcc.stateAfter log))] =
        log ++ [[txn.putChangeOf o (mvcc.findKey o.key (mvcc.stateAfter log))]] := by
      unfold mvcc.commitLog; simp
    have e0 : mvcc.commitLog log [] = log := by unfold mvcc.commitLog; simp
    rw [ht, ← e1, ← txn.pendItems_commitLog, txn.pendItems_putChangeOf, txn.pendItems_commitLog, e0]
    exact txn.winMove_to_target s _ _

/-- **A range delete's lessor-window target** (item 7b): the window's target is the item map after the delete. -/
theorem delWinTgt (w : Option lease.LWin) (rq : IRRModel) (o : OpFull) (log : mvcc.Log) (T : List w64)
    (h : winTgt w rq log T) (hrq : rq.deleteRange = some o) (hk : dispatchKind rq = .deleteRange) :
    ∀ (s : Nat) (T' : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64), w = some (s, T') →
      T' = mvcc.leaseItemsOf (mvcc.stateAfter (mvcc.commitLog log (txn.delChanges (mvcc.stateAfter log) o))) := by
  intro s T' hw
  have := h s T' hw (.applied (mvcc.commitLog log (txn.delChanges (mvcc.stateAfter log) o)) false)
    (by unfold backendStep; rw [hk]; exact ⟨o, hrq, rfl⟩)
    (leaseExactL_other T rq log _ (by rw [hk]; decide) (by rw [hk]; decide))
  simpa [Outcome.logAfter] using this

/-- **A range delete's window drops its range's items** (item 7b): `txn.DeleteRange.spec`'s `winDrops`. -/
theorem delWinDrops (w : Option lease.LWin) (rq : IRRModel) (o : OpFull) (log : mvcc.Log) (T : List w64)
    (h : winTgt w rq log T) (hrq : rq.deleteRange = some o) (hk : dispatchKind rq = .deleteRange) :
    Perennial.EtcdGrove.lease.winDrops w (mvcc.leaseItemsOf (mvcc.stateAfter log)) (txn.delSelOf o) := by
  intro v hv it hsel hpres
  obtain ⟨s, T'⟩ := v
  have ht := delWinTgt w rq o log T h hrq hk s T' hv
  simp only at ht ⊢
  subst ht
  rw [txn.stateAfter_commitLog]
  simp only [mvcc.leaseItemsOf_lookup] at hpres ⊢
  obtain ⟨kv, hkv⟩ : ∃ kv, mvcc.findKey it.Key' (mvcc.stateAfter log) = some kv := by
    cases h' : mvcc.findKey it.Key' (mvcc.stateAfter log) with
    | none => rw [h'] at hpres; exact absurd rfl hpres
    | some kv => exact ⟨kv, rfl⟩
  have hmem : kv ∈ mvcc.stateAfter log := List.mem_of_find?_eq_some hkv
  have hkk : kv.key = it.Key' := by simpa using List.find?_some hkv
  have hin : kv ∈ rangeIn (mvcc.stateAfter log) o := by
    unfold rangeIn
    rw [List.mem_filter]
    exact ⟨hmem, by rw [hkk]; exact (txn.delSelOf_iff o it).1 hsel⟩
  have hks : it.Key' ∈ (rangeIn (mvcc.stateAfter log) o).map EtcdKv.key := by
    rw [← hkk]; exact List.mem_map_of_mem hin
  have hdel : txn.delChanges (mvcc.stateAfter log) o =
      ((rangeIn (mvcc.stateAfter log) o).map EtcdKv.key).map .del := by
    unfold txn.delChanges; rw [List.map_map]; rfl
  rw [hdel, txn.findKey_applyChanges_dels_mem _ _ _ _ hks]
  rfl

/-- **A writing transaction's lessor-window target** (item 7b): with its checks passed at the live set `L`, the
window's target is the item map after its run. -/
theorem txnWinTgt (w : Option lease.LWin) (rq : IRRModel) (t : TxnModel) (log : mvcc.Log) (L : List w64)
    (h : winTgt w rq log L) (hrq : rq.txn = some t) (hk : dispatchKind rq = .txn)
    (hro : txn.txnReadonly t = false)
    (hig : txn.PathsIgnOk (mvcc.stateAfter log) (t.branch (txn.txnOk (mvcc.stateAfter log) t)) ∧
      txn.PathsLeaseOk (mvcc.stateAfter log) L (t.branch (txn.txnOk (mvcc.stateAfter log) t))) :
    ∀ (s : Nat) (T' : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64), w = some (s, T') →
      T' = mvcc.leaseItemsOf (mvcc.stateAfter (mvcc.commitLog log (txn.txnChs log t))) := by
  intro s T' hw
  have := h s T' hw (.applied (mvcc.commitLog log
      (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).2.1) false)
    (by unfold backendStep; rw [hk]
        exact ⟨t, hrq, Or.inr ⟨rfl, fun h => (by rw [hro] at h; cases h), hig.1⟩⟩)
    (by simp only [leaseExactL, hk]
        intro t' ht'; rw [hrq] at ht'; cases ht'
        exact ⟨fun _ => hig.2, fun _ h => by cases h⟩)
  simp only [Outcome.logAfter] at this
  exact this

/-- **A writing transaction's run is within the window** (item 7b): `txnBeginAUW`'s begin premise, from its keys'
distinctness (`txnKeysNodup`, etcd's `checkIntervals`). -/
theorem txnWinOps (w : Option lease.LWin) (rq : IRRModel) (t : TxnModel) (log : mvcc.Log) (L : List w64)
    (h : winTgt w rq log L) (hrq : rq.txn = some t) (hk : dispatchKind rq = .txn)
    (hro : txn.txnReadonly t = false) (hnd : txn.txnKeysNodup t)
    (hig : txn.PathsIgnOk (mvcc.stateAfter log) (t.branch (txn.txnOk (mvcc.stateAfter log) t)) ∧
      txn.PathsLeaseOk (mvcc.stateAfter log) L (t.branch (txn.txnOk (mvcc.stateAfter log) t))) :
    txn.WinOps w (mvcc.stateAfter log) (W64 (log.length : Int)) (mvcc.stateAfter log)
      (t.branch (txn.txnOk (mvcc.stateAfter log) t)) := by
  cases w with
  | none => exact txn.winOps_none _ _ _ _
  | some v =>
    obtain ⟨s, T'⟩ := v
    rw [txnWinTgt _ rq t log L h hrq hk hro hig s T' rfl, txn.stateAfter_commitLog]
    exact txn.winOps_txn_of_nodup s log t
      (by simpa [txn.txnChs, txn.srvRunTxn] using hnd (mvcc.stateAfter log) _ (mvcc.stateAfter_sorted log))

/-- The thread's KV resources at the live set `L`, from the split's pieces (auth-lease S3a). -/
theorem kvOwnAt_of_split (E : AEnv GF) (log : mvcc.Log) (B : mvcc.KBReal) (cr : Int) (L : List w64) :
    (srvApi.wStQ E.γs E.stq log cr ∗ E.Wt E.win) ∗ E.BkTie B ∗ mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗ token E.γl ∗ hookIs B E.f ∗
      txn.leasesKnown L (mvcc.stateAfter log) ∗
      lease.lessorUserW (mvccLeases E.γ) L (mvcc.leaseItemsOf (mvcc.stateAfter log)) E.win ∗ liveHalf E L ∗
      E.RD ⊢ kvOwnAt E log L := by
  iintro ⟨⟨Hw, HWt⟩, Htie, Hbk, Htk, Hhk, Hk, Hu, Hlt, Hrd⟩
  iunfold kvOwnAt
  isplitl [Hw]
  · iexists cr; iexact Hw
  isplitl [Hbk Htk Hhk Htie]
  · iunfold kvBk; iexists B; iframe Hbk Htk Hhk Htie
  iframe Hk Hu Hlt HWt Hrd

/-- **Two writer halves at different logs are impossible** (each holds a half of `γs.st`). -/
theorem wSt_ne_false (γs : srvApi.KVSNames) {q q' : Qp} (l l' : mvcc.Log) (c c' : Int) (h : l ≠ l') :
    srvApi.wStQ (GF := GF) γs q l c ∗ srvApi.wStQ γs q' l' c' ⊢ False := by
  unfold srvApi.wStQ
  iintro ⟨⟨Hs, -⟩, ⟨Hs', -⟩⟩
  icombine Hs Hs' gives %H
  exfalso
  have := H.2
  simp only [Prod.mk.injEq] at this
  exact h this.1

/-- **`mPostF` at the backend with the reader token back** (#89 step 3 P2, the alarm writes'
post: the no-lock fact `φ` on the `Pre` side), from the split's pieces. -/
theorem mPostWF_backend (E : AEnv GF) (a : GoInterface) (log : mvcc.Log) (Pre Post : IProp GF)
    (φ : Prop) (B : mvcc.KBReal) (cr : Int) :
    srvApi.wStQ E.γs E.stq log cr ∗ E.BkTie B ∗ kvRest E log B ∗ (Post ∨ (Pre ∗ ⌜φ⌝)) ∗ bkRT B ⊢
      mPostF E .backend a log Pre Post φ ∗ bkRTOf E := by
  iintro ⟨Hw, Htie, Hr, HPP, Hrt⟩
  icases bkRTOf_intro E B $$ [$Htie $Hrt] with ⟨Htie, Hrt⟩
  isplitr [Hrt]
  · iapply mPostF_backend
    iframe HPP
    iapply kvOwn_of_split E log B cr
    iframe Hw Htie Hr
  · iexact Hrt

/-- **`mPostW` at the backend**, from the split's pieces, the caller's outcome and the reader
token back. -/
theorem mPostW_backend (E : AEnv GF) (a : GoInterface) (log : mvcc.Log) (Pre Post : IProp GF)
    (B : mvcc.KBReal) (cr : Int) :
    srvApi.wStQ E.γs E.stq log cr ∗ E.BkTie B ∗ kvRest E log B ∗ (Post ∨ Pre) ∗ bkRT B ⊢
      mPostW E .backend a log Pre Post := by
  iintro ⟨Hw, Htie, Hr, HPP, Hrt⟩
  icases bkRTOf_intro E B $$ [$Htie $Hrt] with ⟨Htie, Hrt⟩
  iunfold mPostW
  isplitr [Hrt]
  · iapply mPost_backend
    iframe HPP
    iapply kvOwn_of_split E log B cr
    iframe Hw Htie Hr
  · iexact Hrt

/-- `mPreV` (the cluster methods', with `v3`), split as `mPreW`. -/
theorem mPreV_split (v3 : Bool) (E : AEnv GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (log : mvcc.Log) (Pre Q Post : IProp GF)
    {CL : mvcc.KBReal → IProp GF} :
    mPreV v3 E c a info log Pre Q Post CL ⊢ ∃ (cr : Int) (B : mvcc.KBReal), srvApi.wStQ E.γs E.stq log cr ∗
      cPreC v3 (E.Pk B) E.f Pre Q Post (bkRd B) (CL B) ∗ bkWT B ∗ bkRT B ∗ E.BkTie B ∗
      chainRes c a info ∗ kvRest E log B := by
  iintro H
  iunfold mPreV at H
  icases H with ⟨⟨%cr, Hw⟩, Hll, Hrd, Hres, %B, Hbk, Htk, Hhk, Htie, Hwt, Hrt, Hcs⟩
  iexists cr, B
  iframe Hw Hcs Hwt Hrt Htie Hres
  iunfold kvRest
  iframe Hbk Htk Hhk Hll Hrd

/-- **`mPostV`** from the split's pieces, the writer's outcome and the reader token back. -/
theorem mPostV_of (v3 : Bool) (E : AEnv GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (log : mvcc.Log) (Pre Post : IProp GF)
    (B : mvcc.KBReal) (cr : Int) (φ : Prop) :
    srvApi.wStQ E.γs E.stq log cr ∗ E.BkTie B ∗ kvRest E log B ∗ chainRes c a info ∗
      cPost v3 Pre Post φ ∗ bkRT B ⊢ mPostV v3 E c a info log Pre Post φ := by
  iintro ⟨Hw, Htie, Hr, Hres, HPP, Hrt⟩
  icases bkRTOf_intro E B $$ [$Htie $Hrt] with ⟨Htie, Hrt⟩
  iunfold mPostV
  iframe Hres HPP
  isplitl [Hw Htie Hr]
  · iapply kvOwn_of_split E log B cr
    iframe Hw Htie Hr
  · iexact Hrt

/-- **`mPre` without the chain's resources** (strict M1, 2026-11-05): what a wrapper passes on
unchanged, or gives back with `Pre` when it rejects (`mPreRest_reject`). -/
def mPreRest (E : AEnv GF) (log : mvcc.Log) (Pre Q Post : IProp GF)
    (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF := noRd) : IProp GF :=
  iprop((∃ cr : Int, srvApi.wStQ E.γs E.stq log cr) ∗ leasesLive E (mvcc.stateAfter log) ∗ E.RD ∗
    ∃ B : mvcc.KBReal, mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗ token E.γl ∗ hookIs B E.f ∗ E.BkTie B ∗
      srvApi.csContractA (E.Pk B) E.f Pre Q Post (BLf B))

/-- `mPre` is `mPreRest` and the chain's resources. -/
theorem mPre_split_chain {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (E : AEnv GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (log : mvcc.Log) (Pre Q Post : IProp GF) :
    mPre E c a info log Pre Q Post BLf ⊢ mPreRest E log Pre Q Post BLf ∗ chainRes c a info := by
  iintro H
  iunfold mPre at H
  icases H with ⟨Hw, Hll, Hrd, Hres, Hb⟩
  iunfold mPreRest
  iframe

/-- `mPre` from `mPreRest` and the chain's resources. -/
theorem mPre_of_rest {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (E : AEnv GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (log : mvcc.Log) (Pre Q Post : IProp GF) :
    mPreRest E log Pre Q Post BLf ∗ chainRes c a info ⊢ mPre E c a info log Pre Q Post BLf := by
  iintro ⟨H, Hres⟩
  iunfold mPreRest at H
  icases H with ⟨Hw, Hll, Hrd, Hb⟩
  iunfold mPre
  iframe

/-- **`mPreRest` at the live set `T`** (auth-lease S3a2): `mPreAt` without the chain's resources (d6 round (B) B1,
2026-12-08: with the KV writer's contract `csContractK Ch c rq log`, as `mPreAt`). -/
def mPreRestAt (E : AEnv GF) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (T : List w64)
    (X : Outcome → Prop) (Pre Q Post : IProp GF) : IProp GF :=
  iprop((∃ cr : Int, srvApi.wStQ E.γs E.stq log cr) ∗ leasesLiveAt E (mvcc.stateAfter log) T ∗ E.RD ∗
    ∃ B : mvcc.KBReal, mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗ token E.γl ∗ hookIs B E.f ∗ E.BkTie B ∗
      csContractK Ch c rq log true T X (E.Pk B) E.f Pre Q Post (bkRd B))

/-- `mPreAt` is `mPreRestAt` and the chain's resources. -/
theorem mPreAt_split_chain (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (rq : IRRModel) (log : mvcc.Log) (T : List w64)
    {X : Outcome → Prop} (Pre Q Post : IProp GF) :
    mPreAt E Ch c a info rq log T X Pre Q Post ⊢ mPreRestAt E Ch c rq log T X Pre Q Post ∗ chainRes c a info := by
  iintro H
  iunfold mPreAt at H
  icases H with ⟨Hw, Hll, Hrd, Hres, Hb⟩
  iunfold mPreRestAt
  iframe

/-- `mPreAt` from `mPreRestAt` and the chain's resources. -/
theorem mPreAt_of_rest (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (rq : IRRModel) (log : mvcc.Log) (T : List w64)
    {X : Outcome → Prop} (Pre Q Post : IProp GF) :
    mPreRestAt E Ch c rq log T X Pre Q Post ∗ chainRes c a info ⊢ mPreAt E Ch c a info rq log T X Pre Q Post := by
  iintro ⟨H, Hres⟩
  iunfold mPreRestAt at H
  icases H with ⟨Hw, Hll, Hrd, Hb⟩
  iunfold mPreAt
  iframe

/-- `mPreRestAt` forgets its live set (and, for a rejection, the KV writer's close: `csContractK_to_A`). -/
theorem mPreRest_of_at (E : AEnv GF) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (T : List w64)
    {X : Outcome → Prop} (Pre Q Post : IProp GF) (hkeep : closeOk c rq log true T X log) :
    mPreRestAt E Ch c rq log T X Pre Q Post ⊢ mPreRest E log Pre Q Post bkRd := by
  iintro H
  iunfold mPreRestAt at H
  icases H with ⟨Hw, Hll, Hrd, %B, Hbk, Htk, Hhk, Htie, Hcs⟩
  iunfold leasesLiveAt at Hll
  icases Hll with ⟨Hk, Hu, Hlt⟩
  iunfold mPreRest
  iframe Hw Hrd
  isplitl [Hk Hu Hlt]
  · iunfold leasesLive
    iexists T
    iframe
  iexists B
  iframe Hbk Htk Hhk Htie
  iapply csContractK_to_A _ _ _ _ _ _ _ _ _ _ _ hkeep $$ Hcs

/-- **A layer passes `mPreRestAt` on to its inner chain** `c'` (`csContractK_mono`). -/
theorem mPreRestAt_mono (E : AEnv GF) (Ch : KChan GF) (c c' : Chain) (rq : IRRModel) (log : mvcc.Log)
    (T : List w64) {X : Outcome → Prop} (Pre Q Post : IProp GF)
    (h : ∀ oc, chainStep backendStep c' rq log oc → chainStep backendStep c rq log oc) :
    mPreRestAt E Ch c rq log T X Pre Q Post ⊢ mPreRestAt E Ch c' rq log T X Pre Q Post := by
  iintro H
  iunfold mPreRestAt at H
  icases H with ⟨Hw, Hll, Hrd, %B, Hbk, Htk, Hhk, Htie, Hcs⟩
  iunfold mPreRestAt
  iframe Hw Hll Hrd
  iexists B
  iframe Hbk Htk Hhk Htie
  iapply csContractK_mono Ch c c' rq log _ _ _ _ Pre Q Post h $$ Hcs

theorem mPreRestAt_auth (E : AEnv GF) (Ch : KChan GF) (on : Bool) (c : Chain) (rq : IRRModel) (log : mvcc.Log)
    (T : List w64) {X : Outcome → Prop} (Pre Q Post : IProp GF) :
    mPreRestAt E Ch (.auth on c) rq log T X Pre Q Post ⊢ mPreRestAt E Ch c rq log T X Pre Q Post :=
  mPreRestAt_mono E Ch _ c rq log T Pre Q Post (fun oc h => chainStep_auth_inner on c rq log oc h)

/-- (d6 round (B) B2, Finding 11) `mPreRestK_authP`'s, for `mPreRestAt`. -/
theorem mPreRestAt_authP (E : AEnv GF) (Ch : KChan GF) (on : Bool) (c : Chain) (rq : IRRModel) (log : mvcc.Log)
    (T : List w64) {X : Outcome → Prop} (Pre Q Post : IProp GF) (hp : ∀ oc, chainStep backendStep c rq log oc → X oc) :
    mPreRestAt E Ch (.auth on c) rq log T X Pre Q Post ⊢ mPreRestAt E Ch c rq log T (fun _ => True) Pre Q Post := by
  iintro H
  iunfold mPreRestAt at H
  icases H with ⟨Hw, Hll, Hrd, %B, Hbk, Htk, Hhk, Htie, Hcs⟩
  iunfold mPreRestAt
  iframe Hw Hll Hrd
  iexists B
  iframe Hbk Htk Hhk Htie
  iapply csContractK_monoX Ch _ c rq log _ _ _ _ X (fun _ => True) _ E.f Pre Q Post
    (fun oc h1 _ h2 => ⟨chainStep_auth_inner on c rq log oc h1, hp oc h1, h2⟩) $$ Hcs

theorem mPreRestAt_quota (E : AEnv GF) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log)
    (T : List w64) {X : Outcome → Prop} (Pre Q Post : IProp GF) :
    mPreRestAt E Ch (.quota c) rq log T X Pre Q Post ⊢ mPreRestAt E Ch c rq log T X Pre Q Post :=
  mPreRestAt_mono E Ch _ c rq log T Pre Q Post (fun oc h => chainStep_quota_inner c rq log oc h)

theorem mPreRestAt_capped (E : AEnv GF) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log)
    (T : List w64) {X : Outcome → Prop} (Pre Q Post : IProp GF) (hk : cappedRejects (dispatchKind rq) = false)
    (hq : rqTxnFits rq → cappedRejectsRq rq = false) :
    mPreRestAt E Ch (.capped c) rq log T X Pre Q Post ⊢ mPreRestAt E Ch c rq log T X Pre Q Post :=
  mPreRestAt_mono E Ch _ c rq log T Pre Q Post (fun oc h => chainStep_capped_inner c rq log oc hk hq h)

/-- **`mPreK` without the chain's resources** (d6 round (B) B1, 2026-12-08: `mPreRest` with the KV writer's
contract), for `deletePre` and `revokePre`. -/
def mPreRestK (E : AEnv GF) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (X : Outcome → Prop)
    (Pre Q Post : IProp GF) :
    IProp GF :=
  iprop((∃ cr : Int, srvApi.wStQ E.γs E.stq log cr) ∗ leasesLive E (mvcc.stateAfter log) ∗ E.RD ∗
    ∃ B : mvcc.KBReal, mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗ token E.γl ∗ hookIs B E.f ∗ E.BkTie B ∗
      csContractK Ch c rq log false [] X (E.Pk B) E.f Pre Q Post (bkRd B))

/-- `mPreK` is `mPreRestK` and the chain's resources. -/
theorem mPreK_split_chain (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (rq : IRRModel) (log : mvcc.Log) {X : Outcome → Prop} (Pre Q Post : IProp GF) :
    mPreK E Ch c a info rq log X Pre Q Post ⊢ mPreRestK E Ch c rq log X Pre Q Post ∗ chainRes c a info := by
  iintro H
  iunfold mPreK at H
  icases H with ⟨Hw, Hll, Hrd, Hres, Hb⟩
  iunfold mPreRestK
  iframe

/-- `mPreK` from `mPreRestK` and the chain's resources. -/
theorem mPreK_of_rest (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (rq : IRRModel) (log : mvcc.Log) {X : Outcome → Prop} (Pre Q Post : IProp GF) :
    mPreRestK E Ch c rq log X Pre Q Post ∗ chainRes c a info ⊢ mPreK E Ch c a info rq log X Pre Q Post := by
  iintro ⟨H, Hres⟩
  iunfold mPreRestK at H
  icases H with ⟨Hw, Hll, Hrd, Hb⟩
  iunfold mPreK
  iframe

/-- `mPreRestK` gives `mPreRest` (for a rejection: `csContractK_to_A`). -/
theorem mPreRestK_to_A (E : AEnv GF) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log)
    {X : Outcome → Prop} (Pre Q Post : IProp GF) (hkeep : closeOk c rq log false [] X log) :
    mPreRestK E Ch c rq log X Pre Q Post ⊢ mPreRest E log Pre Q Post bkRd := by
  iintro H
  iunfold mPreRestK at H
  icases H with ⟨Hw, Hll, Hrd, %B, Hbk, Htk, Hhk, Htie, Hcs⟩
  iunfold mPreRest
  iframe Hw Hll Hrd
  iexists B
  iframe Hbk Htk Hhk Htie
  iapply csContractK_to_A _ _ _ _ _ _ _ _ _ _ _ hkeep $$ Hcs

/-- **A layer passes `mPreRestK` on to its inner chain** `c'`. -/
theorem mPreRestK_mono (E : AEnv GF) (Ch : KChan GF) (c c' : Chain) (rq : IRRModel) (log : mvcc.Log)
    {X : Outcome → Prop} (Pre Q Post : IProp GF)
    (h : ∀ oc, chainStep backendStep c' rq log oc → chainStep backendStep c rq log oc) :
    mPreRestK E Ch c rq log X Pre Q Post ⊢ mPreRestK E Ch c' rq log X Pre Q Post := by
  iintro H
  iunfold mPreRestK at H
  icases H with ⟨Hw, Hll, Hrd, %B, Hbk, Htk, Hhk, Htie, Hcs⟩
  iunfold mPreRestK
  iframe Hw Hll Hrd
  iexists B
  iframe Hbk Htk Hhk Htie
  iapply csContractK_mono Ch c c' rq log _ _ _ _ Pre Q Post h $$ Hcs

theorem mPreRestK_auth (E : AEnv GF) (Ch : KChan GF) (on : Bool) (c : Chain) (rq : IRRModel) (log : mvcc.Log)
    {X : Outcome → Prop} (Pre Q Post : IProp GF) :
    mPreRestK E Ch (.auth on c) rq log X Pre Q Post ⊢ mPreRestK E Ch c rq log X Pre Q Post :=
  mPreRestK_mono E Ch _ c rq log Pre Q Post (fun oc h => chainStep_auth_inner on c rq log oc h)

/-- (d6 round (B) B2, Finding 11) **The auth layer passes `mPreRestK` inward with the outcome fact discharged**: every
inner outcome is one its verdict `X` admits (`hp`), so the inner contract asks nothing more (`fun _ => True`). -/
theorem mPreRestK_authP (E : AEnv GF) (Ch : KChan GF) (on : Bool) (c : Chain) (rq : IRRModel) (log : mvcc.Log)
    {X : Outcome → Prop} (Pre Q Post : IProp GF) (hp : ∀ oc, chainStep backendStep c rq log oc → X oc) :
    mPreRestK E Ch (.auth on c) rq log X Pre Q Post ⊢ mPreRestK E Ch c rq log (fun _ => True) Pre Q Post := by
  iintro H
  iunfold mPreRestK at H
  icases H with ⟨Hw, Hll, Hrd, %B, Hbk, Htk, Hhk, Htie, Hcs⟩
  iunfold mPreRestK
  iframe Hw Hll Hrd
  iexists B
  iframe Hbk Htk Hhk Htie
  iapply csContractK_monoX Ch _ c rq log _ _ _ _ X (fun _ => True) _ E.f Pre Q Post
    (fun oc h1 _ h2 => ⟨chainStep_auth_inner on c rq log oc h1, hp oc h1, h2⟩) $$ Hcs

theorem mPreRestK_quota (E : AEnv GF) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log)
    {X : Outcome → Prop} (Pre Q Post : IProp GF) :
    mPreRestK E Ch (.quota c) rq log X Pre Q Post ⊢ mPreRestK E Ch c rq log X Pre Q Post :=
  mPreRestK_mono E Ch _ c rq log Pre Q Post (fun oc h => chainStep_quota_inner c rq log oc h)

theorem mPreRestK_capped (E : AEnv GF) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log)
    {X : Outcome → Prop} (Pre Q Post : IProp GF) (hk : cappedRejects (dispatchKind rq) = false)
    (hq : rqTxnFits rq → cappedRejectsRq rq = false) :
    mPreRestK E Ch (.capped c) rq log X Pre Q Post ⊢ mPreRestK E Ch c rq log X Pre Q Post :=
  mPreRestK_mono E Ch _ c rq log Pre Q Post (fun oc h => chainStep_capped_inner c rq log oc hk hq h)

/-- The auth store's reader resource and the lease owner's resource of `mPreRestK`, lent out (`mPreRest_lend`). -/
theorem mPreRestK_lend (E : AEnv GF) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log)
    {X : Outcome → Prop} (Pre Q Post : IProp GF) :
    mPreRestK E Ch c rq log X Pre Q Post ⊢ E.RD ∗ ∃ L : List w64,
      lease.lessorUserW (mvccLeases E.γ) L (mvcc.leaseItemsOf (mvcc.stateAfter log)) E.win ∗
      (E.RD -∗ lease.lessorUserW (mvccLeases E.γ) L (mvcc.leaseItemsOf (mvcc.stateAfter log)) E.win -∗
        mPreRestK E Ch c rq log X Pre Q Post) := by
  iintro H
  iunfold mPreRestK at H
  icases H with ⟨Hw, Hll, Hrd, Hb⟩
  iunfold leasesLive at Hll
  icases Hll with ⟨%L, #Hk, Hu, Hlt⟩
  iframe Hrd
  iexists L
  iframe Hu
  iintro Hrd Hu
  iunfold mPreRestK
  iframe Hw Hrd Hb
  iunfold leasesLive
  iexists L
  iframe Hk Hu Hlt

/-- The auth store's reader resource of `mPreRestK`, lent out (`mPreRest_rd`). -/
theorem mPreRestK_rd (E : AEnv GF) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log)
    {X : Outcome → Prop} (Pre Q Post : IProp GF) :
    mPreRestK E Ch c rq log X Pre Q Post ⊢ E.RD ∗ (E.RD -∗ mPreRestK E Ch c rq log X Pre Q Post) := by
  iintro H
  iunfold mPreRestK at H
  icases H with ⟨Hw, Hll, Hrd, Hb⟩
  iframe Hrd
  iintro Hrd
  iunfold mPreRestK
  iframe

/-- The auth store's reader resource and the lease owner's resource at `T` of `mPreRestAt`, lent out
(`mPreRest_lend` at the live set: the lender gives back the same `T`). -/
theorem mPreRestAt_lend (E : AEnv GF) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (T : List w64)
    {X : Outcome → Prop} (Pre Q Post : IProp GF) :
    mPreRestAt E Ch c rq log T X Pre Q Post ⊢ E.RD ∗
      lease.lessorUserW (mvccLeases E.γ) T (mvcc.leaseItemsOf (mvcc.stateAfter log)) E.win ∗
      (E.RD -∗ lease.lessorUserW (mvccLeases E.γ) T (mvcc.leaseItemsOf (mvcc.stateAfter log)) E.win -∗
        mPreRestAt E Ch c rq log T X Pre Q Post) := by
  iintro H
  iunfold mPreRestAt at H
  icases H with ⟨Hw, Hll, Hrd, Hb⟩
  iunfold leasesLiveAt at Hll
  icases Hll with ⟨#Hk, Hu, Hlt⟩
  iframe Hrd Hu
  iintro Hrd Hu
  iunfold mPreRestAt
  iframe Hw Hrd Hb
  iunfold leasesLiveAt
  iframe Hk Hu Hlt

/-- (d6 round (B) B2, Finding 11) **`mPreAt` at a stronger outcome fact**: every outcome of the chain the method's `X'`
admits, lease-exact at the live set, is one the caller's `X` admits. -/
theorem mPreAt_monoX (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (rq : IRRModel) (log : mvcc.Log) (T : List w64)
    {X X' : Outcome → Prop} (Pre Q Post : IProp GF)
    (h : ∀ oc, chainStep backendStep c rq log oc → X' oc → leaseExactL T rq log oc → X oc) :
    mPreAt E Ch c a info rq log T X Pre Q Post ⊢ mPreAt E Ch c a info rq log T X' Pre Q Post := by
  iintro H
  iunfold mPreAt at H
  icases H with ⟨Hw, Hll, Hrd, Hres, %B, Hbk, Htk, Hhk, Htie, Hcs⟩
  iunfold mPreAt
  iframe Hw Hll Hrd Hres
  iexists B
  iframe Hbk Htk Hhk Htie
  iapply csContractK_monoX Ch c c rq log true true T T X X' _ E.f Pre Q Post
    (fun oc h1 hx h2 => ⟨h1, h oc h1 hx (h2 rfl), h2⟩) $$ Hcs

/-- `mPreAt_monoX`'s, for `mPreK`. -/
theorem mPreK_monoX (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (rq : IRRModel) (log : mvcc.Log)
    {X X' : Outcome → Prop} (Pre Q Post : IProp GF)
    (h : ∀ oc, chainStep backendStep c rq log oc → X' oc → X oc) :
    mPreK E Ch c a info rq log X Pre Q Post ⊢ mPreK E Ch c a info rq log X' Pre Q Post := by
  iintro H
  iunfold mPreK at H
  icases H with ⟨Hw, Hll, Hrd, Hres, %B, Hbk, Htk, Hhk, Htie, Hcs⟩
  iunfold mPreK
  iframe Hw Hll Hrd Hres
  iexists B
  iframe Hbk Htk Hhk Htie
  iapply csContractK_monoX Ch c c rq log false false [] [] X X' _ E.f Pre Q Post
    (fun oc h1 hx h2 => ⟨h1, h oc h1 hx, h2⟩) $$ Hcs

/-- **The `ltHalf` agreement at `mPreAt`'s live set** (`kvOwnAt_ltHalf`'s): in a cluster that grants leases,
`mPreAt`'s live set is the other half's. -/
theorem mPreAt_ltHalf (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (rq : IRRModel) (log : mvcc.Log) (L T : List w64)
    {X : Outcome → Prop} (Pre Q Post : IProp GF) :
    mPreAt E Ch c a info rq log L X Pre Q Post ∗ ltHalf E T ⊢
      ⌜E.lg = true → L = T⌝ ∗ mPreAt E Ch c a info rq log L X Pre Q Post ∗ ltHalf E T := by
  unfold mPreAt leasesLiveAt liveHalf ltHalf
  cases h : E.lg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro ⟨H, -⟩
    isplitl []
    · ipureintro; intro h'; cases h'
    iframe H
    try itrivial
  · simp only [↓reduceIte]
    iintro ⟨⟨Hw, ⟨Hk, Hu, ⟨Hlt,Hg⟩, HWt⟩, Hrd, Hres, Hb⟩, HT⟩
    icombine Hlt HT gives %H
    iframe Hw Hk Hu Hlt Hg HWt Hrd Hres Hb HT
    ipureintro; intro _; exact H.2

/-- **`mPreK` at the caller's live set** (d6 round (B) B2, Finding 10, PROVISIONAL): `mPreK`'s text with the KV writer's
contract at `lg T` (`mPreK` is it at `false []`), what `kvOwnPre` gives a KV method that writes through the store. -/
def mPreKL (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (rq : IRRModel) (log : mvcc.Log) (lg : Bool) (T : List w64) (X : Outcome → Prop) (Pre Q Post : IProp GF) : IProp GF :=
  iprop((∃ cr : Int, srvApi.wStQ E.γs E.stq log cr) ∗ leasesLive E (mvcc.stateAfter log) ∗ E.RD ∗
    chainRes c a info ∗
    ∃ B : mvcc.KBReal, mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗ token E.γl ∗ hookIs B E.f ∗ E.BkTie B ∗
      csContractK Ch c rq log lg T X (E.Pk B) E.f Pre Q Post (bkRd B))

/-- `mPreKL` gives `mPreK` for a request whose outcomes `leaseExactL` does not read (a delete, a revocation). -/
theorem mPreKL_mPreK (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (rq : IRRModel) (log : mvcc.Log) (lg : Bool) (T : List w64)
    {X : Outcome → Prop} (Pre Q Post : IProp GF) (hp : dispatchKind rq ≠ .put) (ht : dispatchKind rq ≠ .txn) :
    mPreKL E Ch c a info rq log lg T X Pre Q Post ⊢ mPreK E Ch c a info rq log X Pre Q Post := by
  iintro H
  iunfold mPreKL at H
  icases H with ⟨Hw, Hll, Hrd, Hres, %B, Hb1, Hb2, Hb3, Hb4, Hcs⟩
  iunfold mPreK
  iframe Hw Hll Hrd Hres
  iexists B
  iframe Hb1 Hb2 Hb3 Hb4
  iapply csContractK_relive Ch c rq log lg false T [] _ E.f Pre Q Post hp ht $$ Hcs

/-- **`mPreKL` at the caller's live set `T0` is `mPreAt` at the lessor's live set `L`**, which is `T0` in a cluster that
grants leases (the apply thread's half `ltHalf E T0`); the contract moves from `E.lg T0` to `true L`. -/
theorem mPreKL_at_ltHalf (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (rq : IRRModel) (log : mvcc.Log) (T0 : List w64)
    {X : Outcome → Prop} (Pre Q Post : IProp GF) :
    mPreKL E Ch c a info rq log E.lg T0 X Pre Q Post ∗ ltHalf E T0 ⊢
      ∃ L, ⌜E.lg = true → L = T0⌝ ∗ mPreAt E Ch c a info rq log L X Pre Q Post ∗ ltHalf E T0 := by
  iintro ⟨H, HT⟩
  iunfold mPreKL at H
  icases H with ⟨Hw, Hll, Hrd, Hres, %B, Hb1, Hb2, Hb3, Hb4, Hcs⟩
  iunfold leasesLive at Hll
  icases Hll with ⟨%L, Hk, Hu, Hlt, HWt⟩
  ihave %HL : ⌜E.lg = true → L = T0⌝ $$ [Hlt HT]
  · iunfold liveHalf at Hlt; icases Hlt with ⟨Hlt,-⟩
    unfold ltHalf
    cases h : E.lg
    · ipureintro; intro h'; cases h'
    · simp only [↓reduceIte]
      icombine Hlt HT gives %H
      ipureintro; intro _; exact H.2
  iexists L
  iframe HT
  isplitr
  · ipureintro; exact HL
  iunfold mPreAt
  iframe Hw Hrd Hres
  isplitl [Hk Hu Hlt HWt]
  · iunfold leasesLiveAt; iframe
  iexists B
  iframe Hb1 Hb2 Hb3 Hb4
  iapply csContractK_monoL Ch c c rq log E.lg true T0 L _ E.f Pre Q Post
    (fun oc h1 h2 => ⟨h1, fun hlg => (HL hlg) ▸ h2 rfl⟩) $$ Hcs

/-- **`putPre` from the class track's certificate** (auth-lease S3a2, Draft §1's `putPre_of_old`): `certPre`
at every outcome, the request, and `mPre` split at its live set. -/
theorem putPre_of_mPre (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (r : Loc) (rq : IRRModel) (o : OpFull)
    (log : mvcc.Log) (Pre Q Post : IProp GF) (T0 : List w64)
    (hw : E.lg = true → winTgt E.win rq log T0) (hn : E.lg = false → E.win = none)
    (h : rq.put = some o ∧ dispatchKind rq = .put ∧ putOk log ∧
      o.key.length ≤ etcdKeyMax ∧ o.val.length ≤ etcdKeyMax) :
    certPre E c rq log ∗ txn.putRequestIs r o ∗ mPreKL E Ch c a info rq log E.lg T0 (fun _ => True) Pre Q Post ∗ ltHalf E T0 ⊢
      putPre E Ch c a info r rq o log Pre Q Post ∗ ltHalf E T0 := by
  iintro ⟨#Hcp, #Hr, Hm, HT⟩
  ihave ⟨%T, %HL, Hm, HT⟩ := mPreKL_at_ltHalf E Ch c a info rq log T0 Pre Q Post $$ [$Hm $HT]
  iframe HT
  iunfold putPre
  isplitr; · ipureintro; exact h
  iframe Hr
  iexists T
  isplitr
  · ipureintro
    cases hlg : E.lg
    · rw [hn hlg]; exact winTgt_none _ _ _
    · rw [HL hlg]; exact hw hlg
  iframe Hm
  iapply certPreT_of_certPre; iexact Hcp

/-- **`txnPre` from the class track's certificate** (as `putPre_of_mPre`). -/
theorem txnPre_of_mPre (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (r : Loc) (rq : IRRModel) (t : TxnModel)
    (log : mvcc.Log) (Pre Q Post : IProp GF) (T0 : List w64)
    (hw : E.lg = true → winTgt E.win rq log T0) (hn : E.lg = false → E.win = none) (hnd : txn.txnKeysNodup t)
    (h : rq.txn = some t ∧ dispatchKind rq = .txn ∧ txn.TxnPreA log t ∧ putOk log ∧
      t.putsLe etcdKeyMax) (tw : txn.TxnModelW) (htw : rq.txnW = some tw) :
    certPre E c rq log ∗ txn.txnRequestIs r t ∗ txn.txnRequestIsW r tw ∗
      mPreKL E Ch c a info rq log E.lg T0 (fun _ => True) Pre Q Post ∗ ltHalf E T0 ⊢
      txnPre E Ch c a info r rq t log Pre Q Post ∗ ltHalf E T0 := by
  iintro ⟨#Hcp, #Hr, #Hrw, Hm, HT⟩
  ihave ⟨%T, %HL, Hm, HT⟩ := mPreKL_at_ltHalf E Ch c a info rq log T0 Pre Q Post $$ [$Hm $HT]
  iframe HT
  iunfold txnPre
  isplitr; · ipureintro; exact h
  iframe Hr
  isplitr
  · iexists tw; iframe Hrw; ipureintro; exact htw
  iexists T
  isplitr
  · ipureintro
    refine ⟨?_, hnd⟩
    cases hlg : E.lg
    · rw [hn hlg]; exact winTgt_none _ _ _
    · rw [HL hlg]; exact hw hlg
  iframe Hm
  iapply certPreT_of_certPre; iexact Hcp

/-- **A rejection**: the thread's KV resources and `Pre` back. -/
theorem mPreRest_reject {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (E : AEnv GF) (log : mvcc.Log) (Pre Q Post : IProp GF) :
    mPreRest E log Pre Q Post BLf ⊢ kvOwn E log ∗ Pre := by
  iintro H
  iunfold mPreRest at H
  icases H with ⟨Hw, Hll, Hrd, %B, Hbk, Htk, Hhk, Htie, Hcs⟩
  iunfold srvApi.csContractA at Hcs
  icases Hcs with ⟨HPre, -, -⟩
  iframe HPre
  iunfold kvOwn
  iframe Hw Hll Hrd
  iunfold kvBk
  iexists B
  iframe

/-- **A rejection of a writing method**: the thread's KV resources, the chain's, `Pre` and the
reader token back. -/
theorem mPreW_reject {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (E : AEnv GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (log : mvcc.Log) (Pre Q Post : IProp GF) :
    mPreW E c a info log Pre Q Post BLf ⊢ kvOwn E log ∗ chainRes c a info ∗ Pre ∗ bkRTOf E := by
  iintro H
  icases mPreW_split E c a info log Pre Q Post $$ H with
    ⟨%cr, %B, Hw, Hcs, -, Hrt, Htie, Hres, Hkv⟩
  icases bkRTOf_intro E B $$ [$Htie $Hrt] with ⟨Htie, Hrt⟩
  iunfold srvApi.csContractA at Hcs
  icases Hcs with ⟨HPre, -, -⟩
  iframe HPre Hres
  isplitr [Hrt]
  · iapply kvOwn_of_split E log B cr
    iframe
  · iexact Hrt

/-- **`mPreW` without the chain's resources** (as `mPreRest`). -/
def mPreWRest (E : AEnv GF) (log : mvcc.Log) (Pre Q Post : IProp GF)
    (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF := noRd) : IProp GF :=
  iprop((∃ cr : Int, srvApi.wStQ E.γs E.stq log cr) ∗ leasesLive E (mvcc.stateAfter log) ∗ E.RD ∗
    ∃ B : mvcc.KBReal, mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗ token E.γl ∗ hookIs B E.f ∗ E.BkTie B ∗ bkWT B ∗ bkRT B ∗
      srvApi.csContractA (E.Pk B) E.f Pre Q Post (BLf B))

theorem mPreW_split_chain {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (E : AEnv GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (log : mvcc.Log) (Pre Q Post : IProp GF) :
    mPreW E c a info log Pre Q Post BLf ⊢ mPreWRest E log Pre Q Post BLf ∗ chainRes c a info := by
  iintro H
  iunfold mPreW at H
  icases H with ⟨Hw, Hll, Hrd, Hres, Hb⟩
  iunfold mPreWRest
  iframe

theorem mPreW_of_rest {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (E : AEnv GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (log : mvcc.Log) (Pre Q Post : IProp GF) :
    mPreWRest E log Pre Q Post BLf ∗ chainRes c a info ⊢ mPreW E c a info log Pre Q Post BLf := by
  iintro ⟨H, Hres⟩
  iunfold mPreWRest at H
  icases H with ⟨Hw, Hll, Hrd, Hb⟩
  iunfold mPreW
  iframe

/-- **A rejection, the contract kept** (the auth layer's rejection lemmas take it). -/
theorem mPreRest_reject_cs {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (E : AEnv GF) (log : mvcc.Log) (Pre Q Post : IProp GF) :
    mPreRest E log Pre Q Post BLf ⊢
      kvOwn E log ∗ ∃ B : mvcc.KBReal, srvApi.csContractA (E.Pk B) E.f Pre Q Post (BLf B) := by
  iintro H
  iunfold mPreRest at H
  icases H with ⟨Hw, Hll, Hrd, %B, Hbk, Htk, Hhk, Htie, Hcs⟩
  isplitr [Hcs]
  · iunfold kvOwn
    iframe Hw Hll Hrd
    iunfold kvBk
    iexists B
    iframe
  · iexists B; iexact Hcs

/-- The auth store's reader resource and the lease owner's resource of `mPreRest`, lent out (as
`kvOwn_lend`). -/
theorem mPreRest_lend {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (E : AEnv GF) (log : mvcc.Log) (Pre Q Post : IProp GF) :
    mPreRest E log Pre Q Post BLf ⊢ E.RD ∗ ∃ L : List w64,
      lease.lessorUserW (mvccLeases E.γ) L (mvcc.leaseItemsOf (mvcc.stateAfter log)) E.win ∗
      (E.RD -∗ lease.lessorUserW (mvccLeases E.γ) L (mvcc.leaseItemsOf (mvcc.stateAfter log)) E.win -∗
        mPreRest E log Pre Q Post BLf) := by
  iintro H
  iunfold mPreRest at H
  icases H with ⟨Hw, Hll, Hrd, Hb⟩
  iunfold leasesLive at Hll
  icases Hll with ⟨%L, #Hk, Hu, Hlt⟩
  iframe Hrd
  iexists L
  iframe Hu
  iintro Hrd Hu
  iunfold mPreRest
  iframe Hw Hrd Hb
  iunfold leasesLive
  iexists L
  iframe Hk Hu Hlt

/-- The auth store's reader resource of `mPreRest`, lent out (as `kvOwn_rd`). -/
theorem mPreRest_rd {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (E : AEnv GF) (log : mvcc.Log) (Pre Q Post : IProp GF) :
    mPreRest E log Pre Q Post BLf ⊢ E.RD ∗ (E.RD -∗ mPreRest E log Pre Q Post BLf) := by
  iintro H
  iunfold mPreRest at H
  icases H with ⟨Hw, Hll, Hrd, Hb⟩
  iframe Hrd
  iintro Hrd
  iunfold mPreRest
  iframe

/-- The auth store's reader resource of `mPreWRest`, lent out. -/
theorem mPreWRest_rd {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (E : AEnv GF) (log : mvcc.Log) (Pre Q Post : IProp GF) :
    mPreWRest E log Pre Q Post BLf ⊢ E.RD ∗ (E.RD -∗ mPreWRest E log Pre Q Post BLf) := by
  iintro H
  iunfold mPreWRest at H
  icases H with ⟨Hw, Hll, Hrd, Hb⟩
  iframe Hrd
  iintro Hrd
  iunfold mPreWRest
  iframe

/-- **A rejection of a writing method** from `mPreWRest`. -/
theorem mPreWRest_reject {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (E : AEnv GF) (log : mvcc.Log) (Pre Q Post : IProp GF) :
    mPreWRest E log Pre Q Post BLf ⊢ kvOwn E log ∗ Pre ∗ bkRTOf E := by
  iintro H
  iunfold mPreWRest at H
  icases H with ⟨Hw, Hll, Hrd, %B, Hbk, Htk, Hhk, Htie, -, Hrt, Hcs⟩
  icases bkRTOf_intro E B $$ [$Htie $Hrt] with ⟨Htie, Hrt⟩
  iunfold srvApi.csContractA at Hcs
  icases Hcs with ⟨HPre, -, -⟩
  iframe HPre
  isplitr [Hrt]
  · iunfold kvOwn
    iframe Hw Hll Hrd
    iunfold kvBk
    iexists B
    iframe
  · iexact Hrt

/-- **`mPreV` without the chain's resources** (as `mPreRest`). -/
def mPreVRest (v3 : Bool) (E : AEnv GF) (log : mvcc.Log) (Pre Q Post : IProp GF)
    (CL : mvcc.KBReal → IProp GF := fun B => iprop(Q ={⊤}=∗ E.Pk B ∗ Post)) : IProp GF :=
  iprop((∃ cr : Int, srvApi.wStQ E.γs E.stq log cr) ∗ leasesLive E (mvcc.stateAfter log) ∗ E.RD ∗
    ∃ B : mvcc.KBReal, mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗ token E.γl ∗ hookIs B E.f ∗ E.BkTie B ∗ bkWT B ∗ bkRT B ∗
      cPreC v3 (E.Pk B) E.f Pre Q Post (bkRd B) (CL B))

theorem mPreV_split_chain (v3 : Bool) (E : AEnv GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (log : mvcc.Log) (Pre Q Post : IProp GF)
    {CL : mvcc.KBReal → IProp GF} :
    mPreV v3 E c a info log Pre Q Post CL ⊢ mPreVRest v3 E log Pre Q Post CL ∗ chainRes c a info := by
  iintro H
  iunfold mPreV at H
  icases H with ⟨Hw, Hll, Hrd, Hres, Hb⟩
  iunfold mPreVRest
  iframe

theorem mPreV_of_rest (v3 : Bool) (E : AEnv GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (log : mvcc.Log) (Pre Q Post : IProp GF)
    {CL : mvcc.KBReal → IProp GF} :
    mPreVRest v3 E log Pre Q Post CL ∗ chainRes c a info ⊢ mPreV v3 E c a info log Pre Q Post CL := by
  iintro ⟨H, Hres⟩
  iunfold mPreVRest at H
  icases H with ⟨Hw, Hll, Hrd, Hb⟩
  iunfold mPreV
  iframe

/-! ### `kvOwnPre` (`uberApplier.dispatch`'s and `Apply`'s resources), split per method -/

/-- `cPreK` with `v3`. -/
theorem cPreK_true {BL : Loc → backend.RView → IProp GF} (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (lg : Bool) (T : List w64)
    (P : IProp GF) (f : GoFunc) {X : Outcome → Prop} (Pre Q Post : IProp GF) :
    cPreK true Ch c rq log lg T X P f Pre Q Post BL ⊢ csContractK Ch c rq log lg T X P f Pre Q Post BL := by
  simp only [cPreK, ↓reduceIte]; exact .rfl

/-- `cPreKL` away from `LeasePrimary` gives `cPreK`. -/
theorem cPreKL_nonLP_le {BL : Loc → backend.RView → IProp GF} {v3 : Bool} {Ch : KChan GF} {c : Chain} {rq : IRRModel}
    {log : mvcc.Log} {lg : Bool} {T : List w64} {X : Outcome → Prop} {P : IProp GF} {f : GoFunc} {Pre Q Post : IProp GF}
    {B : mvcc.KBReal} {ck : GName} {cl : w64} (h : dispatchKind rq ≠ .leasePrimary) :
    cPreKL v3 Ch c rq log lg T X P f Pre Q Post BL B ck cl ⊢ cPreK v3 Ch c rq log lg T X P f Pre Q Post BL := by
  rw [cPreKL_nonLP v3 Ch c rq log lg T P f Pre Q Post B ck cl h]

/-- `cPreKL` at `LeasePrimary` with `v3` gives `cPreLP`. -/
theorem cPreKL_lp_le {BL : Loc → backend.RView → IProp GF} {Ch : KChan GF} {c : Chain} {rq : IRRModel}
    {log : mvcc.Log} {lg : Bool} {T : List w64} {X : Outcome → Prop} {P : IProp GF} {f : GoFunc} {Pre Q Post : IProp GF}
    {B : mvcc.KBReal} {ck : GName} {cl : w64} (h : dispatchKind rq = .leasePrimary) :
    cPreKL true Ch c rq log lg T X P f Pre Q Post BL B ck cl ⊢ cPreLP P f Pre Q Post BL B ck cl := by
  rw [cPreKL_lp Ch c rq log lg T P f Pre Q Post B ck cl h]

/-- `cPreKL`'s `Pre` (the contract dropped). -/
theorem cPreKL_pre {BL : Loc → backend.RView → IProp GF} (v3 : Bool) (Ch : KChan GF) (c : Chain) (rq : IRRModel)
    (log : mvcc.Log) (lg : Bool) (T : List w64) {X : Outcome → Prop} (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF)
    (B : mvcc.KBReal) (ck : GName) (cl : w64) :
    cPreKL v3 Ch c rq log lg T X P f Pre Q Post BL B ck cl ⊢ Pre := by
  unfold cPreKL
  split
  · unfold cPreLP; iintro ⟨H, -⟩; iexact H
  · exact cPreK_pre v3 Ch c rq log lg T P f Pre Q Post

/-- `kvOwnPre` gives `mPreV`'s rest (the same resources, the contract `cPre`: `cPreK_to_cPre`, the request's outcome
keeping the log). -/
theorem kvOwnPre_rest (v3 : Bool) (E : AEnv GF) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log)
    (T : List w64) {X : Outcome → Prop} (Pre Q Post : IProp GF) (hkeep : v3 = true → closeOk c rq log E.lg T X log)
    (hnl : dispatchKind rq ≠ .leasePrimary) (hnc : dispatchKind rq ≠ .compaction) :
    kvOwnPre v3 E Ch c rq log T X Pre Q Post cl bkRd ⊢ mPreVRest v3 E log Pre Q Post := by
  iintro H
  iunfold kvOwnPre at H
  icases H with ⟨Hw, Hll, Hrd, %B, Hbk, Htk, Hhk, Htie, Hwt, Hrt, Hc⟩
  isimp only [cmpLoanRev_other _ Ch rq hnc] at Hc
  ihave Hc := cPreKL_nonLP_le hnl $$ Hc
  iunfold mPreVRest
  iframe Hw Hll Hrd
  iexists B
  iframe Hbk Htk Hhk Htie Hwt Hrt
  iapply cPre_cPreC
  iapply cPreK_to_cPre _ _ _ _ _ _ _ _ _ _ _ _ hkeep $$ Hc

/-- **For a cluster method**: `mPreV` from `kvOwnPre` and the chain's resources. -/
theorem kvOwnPre_mPreV (v3 : Bool) (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (rq : IRRModel) (log : mvcc.Log) (T : List w64)
    {X : Outcome → Prop} (Pre Q Post : IProp GF) (hkeep : v3 = true → closeOk c rq log E.lg T X log)
    (hnl : dispatchKind rq ≠ .leasePrimary) (hnc : dispatchKind rq ≠ .compaction) :
    kvOwnPre v3 E Ch c rq log T X Pre Q Post cl bkRd ∗ chainRes c a info ⊢ mPreV v3 E c a info log Pre Q Post := by
  iintro ⟨H, Hres⟩
  ihave H := kvOwnPre_rest v3 E Ch c rq log T Pre Q Post hkeep hnl hnc $$ H
  iapply mPreV_of_rest v3 E c a info log Pre Q Post
  iframe

/-- **For a method that does not write** (a read, `AuthStatus`, a request with nothing to do):
the thread's KV resources, the reader token, and `Pre` (the contract unused; the write-back token
dropped). -/
theorem kvOwnPre_kvOwn {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (v3 : Bool) (E : AEnv GF) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log)
    (T : List w64) {X : Outcome → Prop} (Pre Q Post : IProp GF) :
    kvOwnPre v3 E Ch c rq log T X Pre Q Post cl BLf ⊢ kvOwn E log ∗ bkRTOf E ∗ Pre := by
  iintro H
  iunfold kvOwnPre at H
  icases H with ⟨Hw, Hll, Hrd, %B, Hbk, Htk, Hhk, Htie, -, Hrt, Hc⟩
  icases bkRTOf_intro E B $$ [$Htie $Hrt] with ⟨Htie, Hrt⟩
  isplitl [Hw Hll Hrd Hbk Htk Hhk Htie]
  · iunfold kvOwn
    iframe Hw Hll Hrd
    iunfold kvBk
    iexists B
    iframe Hbk Htk Hhk Htie
  isplitl [Hrt]
  · iexact Hrt
  cases he : cmpLoanRev v3 Ch rq with
  | none =>
    isimp only [he] at Hc
    iapply cPreKL_pre $$ Hc
  | some rev =>
    isimp only [he, cmpCS, Bool.true_eq_false, ↓reduceIte] at Hc
    icases Hc with ⟨Hpre,-⟩
    iexact Hpre

/-- **For a KV method that writes through the store** (`Put`, `DeleteRange`, `Txn`, `LeaseRevoke`; d6 round (B) B1,
2026-12-08): `mPreKL` at the caller's live set from `kvOwnPre true` and the chain's resources, the reader token aside
(the write-back token dropped: the store's own write takes none). -/
theorem kvOwnPre_mPreK (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (rq : IRRModel) (log : mvcc.Log) (T : List w64)
    {X : Outcome → Prop} (Pre Q Post : IProp GF)
    (hnl : dispatchKind rq ≠ .leasePrimary) (hnc : dispatchKind rq ≠ .compaction) :
    kvOwnPre true E Ch c rq log T X Pre Q Post cl bkRd ∗ chainRes c a info ⊢
      mPreKL E Ch c a info rq log E.lg T X Pre Q Post ∗ bkRTOf E := by
  iintro ⟨H, Hres⟩
  iunfold kvOwnPre at H
  icases H with ⟨Hw, Hll, Hrd, %B, Hbk, Htk, Hhk, Htie, -, Hrt, Hc⟩
  isimp only [cmpLoanRev_other _ Ch rq hnc] at Hc
  ihave Hc := cPreKL_nonLP_le hnl $$ Hc
  icases bkRTOf_intro E B $$ [$Htie $Hrt] with ⟨Htie, Hrt⟩
  isplitr [Hrt]
  · iunfold mPreKL
    iframe Hw Hll Hrd Hres
    iexists B
    iframe Hbk Htk Hhk Htie
    simp only [cPreK, ↓reduceIte]
    iexact Hc
  iexact Hrt

/-- The compaction branch gives the method exactly the right contract for
the current environment. Ordinary requests use the log-preserving close. -/
theorem kvOwnPre_mPreCmp (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (rq : IRRModel) (log : mvcc.Log) (T : List w64)
    {X : Outcome → Prop} (Pre Q Post : IProp GF) (rev : w64)
    (hk : dispatchKind rq = .compaction) (hs : rq.compaction = some rev)
    (hkeep : closeOk c rq log E.lg T X log) :
    kvOwnPre true E Ch c rq log T X Pre Q Post cl bkRd ∗ chainRes c a info ⊢
      mPreCmp (Ch.loan) E c a info log rev Pre Q Post ∗ bkRTOf E := by
  iintro ⟨H,Hres⟩
  iunfold kvOwnPre at H
  icases H with ⟨Hw,Hll,Hrd,%B,Hbk,Htk,Hhk,Htie,-,Hrt,Hc⟩
  icases bkRTOf_intro E B $$ [$Htie $Hrt] with ⟨Htie,Hrt⟩
  isplitr [Hrt]
  · iunfold mPreCmp
    iframe Hw Hll Hrd Hres
    iexists B
    iframe Hbk Htk Hhk Htie
    cases he : Ch.loan with
    | true =>
      isimp only [cmpLoanRev, hk, he, hs, and_self, ↓reduceIte] at Hc
      iexact Hc
    | false =>
      isimp only [cmpLoanRev, he, Bool.false_eq_true, and_false, ↓reduceIte] at Hc
      have hnl : dispatchKind rq ≠ .leasePrimary := by rw [hk]; decide
      ihave Hc := cPreKL_nonLP_le hnl $$ Hc
      simp only [cmpCS, ↓reduceIte]
      iapply csContractK_to_A _ _ _ _ _ _ _ _ _ _ _ hkeep
      iapply cPreK_true $$ Hc
  iexact Hrt

/-- Administrative methods retain the ordinary critical section. -/
theorem kvOwnPre_mPre {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (rq : IRRModel) (log : mvcc.Log) (T : List w64)
    {X : Outcome → Prop} (Pre Q Post : IProp GF) (hkeep : closeOk c rq log E.lg T X log)
    (hnl : dispatchKind rq ≠ .leasePrimary) (hnc : dispatchKind rq ≠ .compaction) :
    kvOwnPre true E Ch c rq log T X Pre Q Post cl BLf ∗ chainRes c a info ⊢
      mPre E c a info log Pre Q Post BLf ∗ bkRTOf E := by
  iintro ⟨H, Hres⟩
  iunfold kvOwnPre at H
  icases H with ⟨Hw, Hll, Hrd, %B, Hbk, Htk, Hhk, Htie, -, Hrt, Hc⟩
  isimp only [cmpLoanRev_other _ Ch rq hnc] at Hc
  ihave Hc := cPreKL_nonLP_le hnl $$ Hc
  icases bkRTOf_intro E B $$ [$Htie $Hrt] with ⟨Htie, Hrt⟩
  isplitr [Hrt]
  · iunfold mPre
    iframe Hw Hll Hrd Hres
    iexists B
    iframe Hbk Htk Hhk Htie
    iapply csContractK_to_A _ _ _ _ _ _ _ _ _ _ _ hkeep
    iapply cPreK_true $$ Hc
  iexact Hrt

/-- **For a method whose component writes the backend** (the merge of `lean`, 2026-11-06: the
lessor's grant, `grantPre`): `mPreW` from `kvOwnPre true` and the chain's resources. -/
theorem kvOwnPre_mPreW {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (rq : IRRModel) (log : mvcc.Log) (T : List w64)
    {X : Outcome → Prop} (Pre Q Post : IProp GF) (hkeep : closeOk c rq log E.lg T X log)
    (hnl : dispatchKind rq ≠ .leasePrimary) (hnc : dispatchKind rq ≠ .compaction) :
    kvOwnPre true E Ch c rq log T X Pre Q Post cl BLf ∗ chainRes c a info ⊢ mPreW E c a info log Pre Q Post BLf := by
  iintro ⟨H, Hres⟩
  iunfold kvOwnPre at H
  icases H with ⟨Hw, Hll, Hrd, %B, Hbk, Htk, Hhk, Htie, Hwt, Hrt, Hc⟩
  isimp only [cmpLoanRev_other _ Ch rq hnc] at Hc
  ihave Hc := cPreKL_nonLP_le hnl $$ Hc
  iunfold mPreW
  iframe Hw Hll Hrd Hres
  iexists B
  iframe Hbk Htk Hhk Htie Hwt Hrt
  iapply csContractK_to_A _ _ _ _ _ _ _ _ _ _ _ hkeep
  iapply cPreK_true $$ Hc

/-- **`kvOwnPre` lends the auth store's reader resource** (`uberApplier.Apply`'s `rdLend`, as
`rdLend_kvOwn`). -/
theorem rdLend_kvOwnPre {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (v3 : Bool) (E : AEnv GF) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (W : IProp GF)
    (log : mvcc.Log) (T : List w64) {X : Outcome → Prop} (Pre Q Post Y : IProp GF) :
    ⊢ rdLend E iprop(W ∗ kvOwnPre v3 E Ch c rq log T X Pre Q Post cl BLf ∗ Y) := by
  unfold rdLend
  iintro !> ⟨HX, Hkv, HY⟩
  iunfold kvOwnPre at Hkv
  icases Hkv with ⟨Hw, Hll, Hrd, Hb⟩
  iframe Hrd
  iintro Hrd
  iframe HX HY
  iunfold kvOwnPre
  iframe


/-! ### (I-L; D67 lead 24) the installed writer's cluster close (`kvOwnPreC`, `kvOwnPreO`) -/

theorem rdLend_kvOwnPreC {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (v3 : Bool) (E : AEnv GF)
    (rq : IRRModel) (W : IProp GF) (log : mvcc.Log) (rs : RestM) (Pre Q Post Y : IProp GF) :
    ⊢ rdLend E iprop(W ∗ kvOwnPreC v3 E rq log rs Pre Q Post BLf ∗ Y) := by
  unfold rdLend
  iintro !> ⟨HX, Hkv, HY⟩
  iunfold kvOwnPreC at Hkv
  icases Hkv with ⟨Hw, Hll, Hrd, Hb⟩
  iframe Hrd
  iintro Hrd
  iframe HX HY
  iunfold kvOwnPreC
  iframe

theorem rdLend_kvOwnPreO {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (cc v3 : Bool) (E : AEnv GF)
    (Ch : KChan GF) (c : Chain) (rq : IRRModel) (W : IProp GF) (log : mvcc.Log) (T : List w64) {X : Outcome → Prop}
    (rs : RestM) (Pre Q Post Y : IProp GF) :
    ⊢ rdLend E iprop(W ∗ kvOwnPreO cc v3 E Ch c rq log T X rs Pre Q Post cl BLf ∗ Y) := by
  cases cc
  · simp only [kvOwnPreO, Bool.false_eq_true, ↓reduceIte]; exact rdLend_kvOwnPre v3 E Ch c rq W log T Pre Q Post Y
  · simp only [kvOwnPreO, ↓reduceIte]; exact rdLend_kvOwnPreC v3 E rq W log rs Pre Q Post Y

theorem kvOwnPreO_kvOwn {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (cc v3 : Bool) (E : AEnv GF)
    (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (T : List w64) {X : Outcome → Prop} (rs : RestM)
    (Pre Q Post : IProp GF) :
    kvOwnPreO cc v3 E Ch c rq log T X rs Pre Q Post cl BLf ⊢ kvOwn E log ∗ bkRTOf E ∗ Pre := by
  cases cc
  · simp only [kvOwnPreO, Bool.false_eq_true, ↓reduceIte]; exact kvOwnPre_kvOwn v3 E Ch c rq log T Pre Q Post
  simp only [kvOwnPreO, ↓reduceIte]
  iintro H
  iunfold kvOwnPreC at H
  icases H with ⟨Hw, Hll, Hrd, %B, Hbk, Htk, Hhk, Htie, -, Hrt, Hc⟩
  icases bkRTOf_intro E B $$ [$Htie $Hrt] with ⟨Htie, Hrt⟩
  isplitl [Hw Hll Hrd Hbk Htk Hhk Htie]
  · iunfold kvOwn
    iframe Hw Hll Hrd
    iunfold kvBk
    iexists B
    iframe Hbk Htk Hhk Htie
  isplitl [Hrt]
  · iexact Hrt
  iapply cPreC_pre $$ Hc

theorem kvOwnPreO_false {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (v3 : Bool) (E : AEnv GF)
    (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (T : List w64) (X : Outcome → Prop) (rs : RestM)
    (Pre Q Post : IProp GF) :
    kvOwnPreO false v3 E Ch c rq log T X rs Pre Q Post cl BLf ⊢ kvOwnPre v3 E Ch c rq log T X Pre Q Post cl BLf := by
  simp only [kvOwnPreO, Bool.false_eq_true, ↓reduceIte]; exact .rfl

theorem kvOwnPreO_true {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (v3 : Bool) (E : AEnv GF)
    (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (T : List w64) (X : Outcome → Prop) (rs : RestM)
    (Pre Q Post : IProp GF) :
    kvOwnPreO true v3 E Ch c rq log T X rs Pre Q Post cl BLf ⊢ kvOwnPreC v3 E rq log rs Pre Q Post BLf := by
  simp only [kvOwnPreO, ↓reduceIte]; exact .rfl

/-- I-L. **For a cluster method at the installed writer**: `mPreV` with the writer's close. -/
theorem kvOwnPreC_mPreV (v3 : Bool) (E : AEnv GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (rq : IRRModel) (log : mvcc.Log) (rs : RestM)
    (Pre Q Post : IProp GF) :
    kvOwnPreC v3 E rq log rs Pre Q Post bkRd ∗ chainRes c a info ⊢
      mPreV v3 E c a info log Pre Q Post (restWrCl E rq rs Q Post) := by
  iintro ⟨H, Hres⟩
  iunfold kvOwnPreC at H
  icases H with ⟨Hw, Hll, Hrd, %B, Hbk, Htk, Hhk, Htie, Hwt, Hrt, Hc⟩
  iunfold mPreV
  iframe Hw Hll Hrd Hres
  iexists B
  iframe

/-- I-L. `mPreV`'s close changed (only its `v3` case reads it). -/
theorem mPreV_CL (v3 : Bool) (E : AEnv GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (log : mvcc.Log) (Pre Q Post : IProp GF)
    (CL CL' : mvcc.KBReal → IProp GF) (h : v3 = true → ∀ B, CL B ⊢ CL' B) :
    mPreV v3 E c a info log Pre Q Post CL ⊢ mPreV v3 E c a info log Pre Q Post CL' := by
  iintro H
  iunfold mPreV at H
  icases H with ⟨Hw, Hll, Hrd, Hres, %B, Hbk, Htk, Hhk, Htie, Hwt, Hrt, Hc⟩
  iunfold mPreV
  iframe Hw Hll Hrd Hres
  iexists B
  iframe Hbk Htk Hhk Htie Hwt Hrt
  cases v3
  · simp only [cPreC, Bool.false_eq_true, ↓reduceIte]; iexact Hc
  · iapply cPreC_mono $$ [$Hc]
    iintro Hc
    iapply (h rfl B) $$ Hc

/-- I-L. Neither cluster field set, nor the alarm one: not a rest-bucket write. -/
theorem not_restWrRq (rq : IRRModel) (h1 : rq.clusterVersionSet = none) (h2 : rq.clusterMemberAttrSet = none)
    (h3 : rq.alarm = none) : ¬ restWrRq rq := by
  unfold restWrRq
  rintro (h | h | h) <;> simp only [dispatchKind, ite_eq_iff', reduceCtorEq, and_false, false_or, or_false] at h <;>
    simp_all

end lemmas

end apply
end EtcdGrove
end Perennial
