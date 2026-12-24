/- Lean-first (no Rocq counterpart).

# The shared KV: an owner's transactions, with their callers' updates (#102 item 13, 2026-12-24)

An owner of a prefix `p` of the shared KV (`kvPfxH`) gives the clients of a transaction library what the library asks of
etcd (`isEtcdTxnKVU`, `isEtcdReadTxnKV`): the library's callers see the current key-values under `p` through
`kvPfxView γ`, whose `own` is the owner's half of them, and the library's view of etcd's past is the model
`etcdModelOfKV (pfxNames γk γh)`, which reads the shared history of the KV's changes (`γh`) and nothing else (no
allocation; the same for every client). Here are the updates: a transaction's step of the KV, run with its caller's
update (`kvPfx_txnAu`), and what is known of the states it fires at (`kvs_of_start`, `etcdHist_of_changes`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVPfxHV
public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvTxnUpdate
public import Proof.go_etcd_io.etcd.client.v3.EtcdModelKV
public import Proof.go_etcd_io.etcd.client.v3.ServerKVTxnDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver concurrency client

section pure
variable [GooseExts]

/-- **The start of a cluster with no store and no compaction**, at a positive revision. -/
def KVFresh (σ₀ : KVState) : Prop := σ₀.compacted = 0 ∧ σ₀.base.kvs = [] ∧ 1 ≤ σ₀.rev

/-- The key-values of a state extending such a start are those its changes leave. -/
theorem kvs_of_start {σ₀ σ : KVState} (h0 : KVFresh σ₀) (h : KVExt σ₀ σ) : σ.kvs = mvcc.stateAfter σ.log := by
  rw [← kvStateOf_kvs σ.log (lt := σ.leases), KVState.kvs_eq, KVState.kvs_eq, h.1, h0.1, h.2.1, h0.2.1]
  have : mvcc.stateAt σ.log 0 = [] := txn.stateAt_zero_nil _ rfl
  simp only [kvStateOf, this]
  rw [kvs_storeOf _ List.Pairwise.nil]
  rfl

theorem KVFresh.rev_eq {σ₀ σ : KVState} (h0 : KVFresh σ₀) (h : KVExt σ₀ σ) : σ.rev = σ.changes.length := by
  rw [h.rev_eq, h0.1, Nat.zero_add]

/-- The revision of a state extending such a start is positive. -/
theorem KVFresh.rev_pos {σ₀ σ : KVState} (h0 : KVFresh σ₀) (h : KVExt σ₀ σ) : 1 ≤ σ.rev :=
  Nat.le_trans h0.2.2 h.rev_le

/-- A transaction's step commits its run's changes, or does nothing (a refused one, a dead lease). -/
theorem kvOpStep_txn_or (t : TxnModel) (σ : KVState) :
    kvOpStep (.txn t) σ = σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1 ∨
      kvOpStep (.txn t) σ = σ := by
  simp only [kvOpStep]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The changes of operations under `p` are of keys under `p`. -/
theorem srvOps_under (p : GoString) (s0 : List EtcdKv) (r : w64) :
    ∀ (ops : List TxnOp) (s : List EtcdKv), (∀ op ∈ ops, TxnOp.plain op ∧ op.Under p) →
      ∀ c ∈ (txn.srvOps s0 r s ops).1, p <+: c.key
  | [], _, _ => by simp [txn.srvOps]
  | op :: ops, s, h => by
    simp only [txn.srvOps_cons, List.mem_append]
    rintro c (hc | hc)
    · obtain ⟨hp, hu⟩ := h op List.mem_cons_self
      cases op with
      | get o => simp [txn.srvOp] at hc
      | put k v l => simp only [txn.srvOp, List.mem_singleton] at hc; subst hc; exact hu
      | putKeep k v => simp only [txn.srvOp, List.mem_singleton] at hc; subst hc; exact hu
      | putIgnVal k l => simp only [txn.srvOp, List.mem_singleton] at hc; subst hc; exact hu
      | delete o =>
        simp only [txn.srvOp, List.mem_map] at hc
        obtain ⟨w, hw, rfl⟩ := hc
        exact hu _ (List.mem_filter.1 hw).2
      | txn _ _ _ => exact hp.elim
    · exact srvOps_under p s0 r ops _ (fun o ho => h o (List.mem_cons_of_mem _ ho)) c hc

/-- **A transaction under `p` is local to `p`.** -/
theorem pfxLocal_txnUnder (p : GoString) (t : TxnModel) (hp : TxnModel.plain t) (hu : t.Under p) :
    PfxLocal p (kvOpStep (.txn (txnWireOf t))) := by
  apply pfxLocal_txn
  intro σ c hc
  rw [srvRunTxn_wire] at hc
  refine srvOps_under p _ _ _ _ (fun op ho => ⟨plain_branch t hp _ op ho, ?_⟩) c hc
  have := branch_mem t _ op ho
  rcases List.mem_append.1 this with h | h
  · exact hu.2.1 op h
  · exact hu.2.2 op h

/-- **A writing step, as the library's model runs the transaction** on the key-values under `p`. -/
theorem kvOpStep_txn_wrote (p : GoString) (t : TxnModel) (hp : TxnModel.plain t) (hu : t.Under p) (σ : KVState)
    (h : (kvOpStep (.txn (txnWireOf t)) σ).rev ≠ σ.rev) :
    (kvOpStep (.txn (txnWireOf t)) σ).rev = σ.rev + 1 ∧
      pfxView p (kvOpStep (.txn (txnWireOf t)) σ) =
        (runTxn (W64 ((σ.rev + 1 : Nat) : Int)) (pfxView p σ) t).2.1 ∧
      txnWrote (runTxn (W64 ((σ.rev + 1 : Nat) : Int)) (pfxView p σ) t).2.2 = true := by
  have hfl := srvRunTxn_runTxn_flat (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t (flat_branch t hp _)
  rcases kvOpStep_txn_or (txnWireOf t) σ with h1 | h1
  · rw [srvRunTxn_wire] at h1
    have hcs : (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1 ≠ [] := by
      intro hn; rw [hn, KVState.commit_nil] at h1; exact h (by rw [h1])
    have hrun := runTxn_underPfx p (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t σ.kvs_sorted hp hu
    rw [h1]
    refine ⟨KVState.commit_rev σ _ hcs, ?_, ?_⟩
    · show txn.underPfx p _ = (runTxn _ (txn.underPfx p σ.kvs) t).2.1
      rw [hrun, KVState.commit_kvs σ _ hcs, hfl.2.1]
    · show txnWrote (runTxn _ (txn.underPfx p σ.kvs) t).2.2 = true
      rw [hrun, ← hfl.2.2]
      have hnil := srvOps_changes_nil σ.kvs (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs _
        (plain_branch t hp (txn.txnOk σ.kvs t))
      cases hw : txnWrote (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.2
      · exact absurd (hnil.2 hw) hcs
      · rfl
  · exact absurd (by rw [h1]) h

theorem kvOpStep_txn_same (t : TxnModel) (σ : KVState) (h : (kvOpStep (.txn t) σ).rev = σ.rev) :
    kvOpStep (.txn t) σ = σ := by
  rcases kvOpStep_txn_or t σ with h1 | h1
  · by_cases hcs : (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1 = []
    · rw [h1, hcs, KVState.commit_nil]
    · rw [h1, KVState.commit_rev σ _ hcs] at h; omega
  · exact h1

theorem pfxView_wf (p : GoString) (σ : KVState) : EtcdStateWf p (pfxView p σ) := by
  refine ⟨?_, fun v hv => by simpa using (List.mem_filter.1 hv).2⟩
  rw [List.pairwise_map]
  exact σ.kvs_sorted.filter _

/-- **The names of the model of etcd's past that the shared KV's history `γh` gives** (it reads `kv` and `ch` only: no
token of a revision, no law of the log). -/
abbrev pfxNames (γk : KVNames) (γh : GName) : KMNames := { kv := γk, ch := γh, tok := γh, W := fun _ => True }

end pure

/-- **What an owner's clients own of the KV's current key-values**: the owner's half of those under its prefix. They run
their updates with the shared KV's invariant open, and may attach a lease if the cluster's lease mode `lm` has them. -/
def kvPfxView {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] [GooseGlobalGS HasLC.hasLC GF]
    (γ : GName) (lm : lease.Mode) : EtcdView GF where
  X := List EtcdKv
  own v := ghostVar γ (1 : Qp).half v
  shows v s := v = s
  mask := ((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑kvShareN
  lease l := l = W64 0 ∨ lm = .revocable

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A client's invariant at a name of its own is available to its callers' updates.** -/
theorem kvPfxView_mask (γ : GName) (lm : lease.Mode) (s : String) (hs : s ≠ "share") :
    (↑(client.kvClientN .@ s) : CoPset) ⊆ (kvPfxView (GF := GF) γ lm).mask := by
  intro p hp
  show p ∈ (((⊤ : CoPset) \ (↑srvRaftN : CoPset)) \ (↑kvN : CoPset)) \ (↑kvShareN : CoPset)
  rw [Std.LawfulSet.mem_diff]
  exact ⟨client.kvClientN_mask p (nclose_subseteq client.kvClientN s p hp),
    fun h => ndot_ne_disjoint client.kvClientN hs p ⟨hp, h⟩⟩

/-- **The state after any changes of the KV is one of its history**, answered or not. -/
theorem etcdHist_of_changes (γ : KMNames) (pfx : GoString) (l : List (List mvcc.Change)) (hl : l.length + 1 < 2 ^ 63) :
    monoListLbOwn γ.ch l ⊢
      etcdHist (GF := GF) (EM := etcdModelOfKV γ) pfx (txn.underPfx pfx (mvcc.stateAfter ([] :: l : mvcc.Log))) := by
  iintro #Hl
  unfold etcdHist
  rw [etcdModelOfKV_etcdState]
  isplitr
  · ipureintro
    intro v hv
    have hv := (txn.mem_underPfx.1 hv).1
    rw [← mvcc.stateAt_last] at hv
    have h1 := txn.stateAt_createRev_pos ([] :: l : mvcc.Log) rfl (by simpa using hl) _ (by simp) v hv
    have h2 := txn.stateAt_revInv ([] :: l : mvcc.Log) (by simpa using hl) _ (by simp) v hv
    unfold txn.RevInv at h2
    simp only [List.length_cons, Nat.add_sub_cancel] at h2
    rw [txn.hl_sint_eq _ (by omega)]
    omega
  imodintro
  iintro %a %s0 #Hs
  iunfold kmEtcdState at Hs
  icases Hs with ⟨%W, #HW, %h⟩
  iunfold kmLog at HW
  icases HW with ⟨%l2, #Hl2, %hW⟩
  ihave %Hp := mono_list_lb_valid γ.ch l l2 $$ Hl Hl2
  ipureintro
  obtain ⟨h0, h1, rfl⟩ := h
  obtain ⟨L, p1, p2, hL⟩ := km_longer_log
    (prefix_cmp_of (List.prefix_refl _) hW.1 (Hp.imp log_prefix_of log_prefix_of))
  have hLl : L.length < 2 ^ 63 := by
    rcases hL with rfl | rfl
    · simpa using hl
    · exact hW.2.2.1
  intro v hv v' hv'
  have hv := (txn.mem_underPfx.1 hv).1
  have hv' := (txn.mem_underPfx.1 hv').1
  rw [← mvcc.stateAt_last, ← txn.stateAt_of_prefix p1 (by simp)] at hv'
  rw [← txn.stateAt_of_prefix p2 (by omega)] at hv
  have q1 := p1.length_le
  have q2 := p2.length_le
  simp only [List.length_cons, Nat.add_sub_cancel] at q1 hv'
  exact txn.stateAt_modrev_det L hLl _ _ (by omega) (by omega) v hv v' hv'

/-- **What the update of the transaction `t` leaves**, fired at the state `σ` (after the changes `lf`): the changes before
and after it, and `Post` of the revision it made, or `Pre` back if it made none. -/
def kvPfxTxnQ (p : GoString) (γh : GName) (σ₀ : KVState) (t : TxnModel) (lf : List (List mvcc.Change))
    (Pre : IProp GF) (Post : w64 → List EtcdKv → List EtcdKv → IProp GF) (σ : KVState) : IProp GF :=
  iprop(monoListLbOwn γh σ.changes ∗ monoListLbOwn γh (kvOpStep (.txn (txnWireOf t)) σ).changes ∗
    ⌜lf <+: σ.changes ∧ KVExt σ₀ σ⌝ ∗
    (if (kvOpStep (.txn (txnWireOf t)) σ).rev = σ.rev then Pre
      else Post (W64 ((σ.rev + 1 : Nat) : Int)) (pfxView p σ)
        (runTxn (W64 ((σ.rev + 1 : Nat) : Int)) (pfxView p σ) t).2.1))

/-- **An owner's transaction, run with its caller's update** (`etcdUpdate`, through `kvPfxView`): the update of the KV
that `txn.Commit.spec` takes. The caller's update runs if the transaction makes a revision. -/
theorem kvPfx_txnAu (γk : KVNames) (p : GoString) (γ γh : GName) (σ₀ : KVState) (h0 : KVFresh σ₀) (lm : lease.Mode)
    (t : TxnModel) (hp : TxnModel.plain t) (hu : t.Under p) (lo : w64) (lf : List (List mvcc.Change))
    (hlo : sint.Z lo ≤ lf.length) (Pre : IProp GF) (Post : w64 → List EtcdKv → List EtcdKv → IProp GF) :
    kvPfxH (Gg := hG.goose_globalGS) γk p γ (fun _ => True) γh σ₀ ∗ monoListLbOwn γh lf ∗ Pre ∗
      etcdUpdate (kvPfxView γ lm) Pre (txnStep (EM := etcdModelOfKV (pfxNames γk γh)) p lo t) Post ⊢
    AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
      <{ etcdKV γk (kvOpStep (.txn (txnWireOf t)) σ) ∗ ⌜kvRoom σ⌝, COMM kvPfxTxnQ p γh σ₀ t lf Pre Post σ }> := by
  have hf := pfxLocal_txnUnder p t hp hu
  have Hm : (↑kvShareN : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvN := fun x hx =>
    client.kvClientN_mask x (nclose_subseteq client.kvClientN "share" x hx)
  iintro ⟨#Hpfx, #Hlf, HPre, #Hupd⟩
  iunfold kvPfxH at Hpfx
  icases Hpfx with ⟨%ps, %qs, %i, %ok, %Hps, #Hsh⟩
  obtain ⟨Hap, Hi, Hok⟩ := Hps
  have Hi' : (ps ++ qs)[i]? = some (p, γ) := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 Hi).1]; exact Hi
  iunfold kvPfxInv at Hsh
  iunfold etcdUpdate at Hupd
  simp only [kvPfxView]
  iauintro
  unfold atomic_acc
  iinv Hsh with >Hs Hcloses
  icases Hs with ⟨%σ, Hσ, Hviews, Hqs, Hh, %Hσok⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  imod Hupd $$ HPre with ⟨%v, Hhalf, Hc⟩
  imodintro
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    icases Hc with ⟨Hc, -⟩
    imod Hc $$ Hhalf with HPre
    imod Hcloses $$ [Hσ Hviews Hqs Hh] with -
    · inext; iexists σ; iframe Hσ Hviews Hqs Hh; ipureintro; exact Hσok
    imodintro
    iexact HPre
  · iintro ⟨Hσ, %Hroom⟩
    ihave %Hp := mono_list_auth_lb_valid (GF := GF) γh 1 σ.changes lf $$ Hh Hlf
    by_cases hrev : (kvOpStep (.txn (txnWireOf t)) σ).rev = σ.rev
    · -- no revision: the caller's update did not run
      ihave #Hlb := monoListLbOwn_get γh 1 σ.changes $$ Hh
      icases Hc with ⟨Hc, -⟩
      imod Hc $$ Hhalf with HPre
      have hsame := kvOpStep_txn_same _ σ hrev
      rw [hsame]
      imod Hcloses $$ [Hσ Hviews Hqs Hh] with -
      · inext; iexists σ; iframe Hσ Hviews Hqs Hh; ipureintro; exact Hσok
      imodintro
      unfold kvPfxTxnQ
      rw [hsame]
      simp only [↓reduceIte]
      iframe Hlb HPre
      ipureintro; exact ⟨Hp.2, Hσok.1⟩
    · obtain ⟨hr1, hview, hwr⟩ := kvOpStep_txn_wrote p t hp hu σ hrev
      obtain ⟨hc, hb, new, hnew, hloc⟩ := hf.2 σ
      icases (views_acc ps i p γ Hi σ).1 $$ Hviews with ⟨Hown, Hrest⟩
      ihave %Hv := ghostVar_agree γ v _ (pfxView p σ) _ $$ Hhalf Hown
      subst Hv
      imod (ghostVar_update_halves (pfxView p (kvOpStep (.txn (txnWireOf t)) σ)) γ (pfxView p σ) (pfxView p σ))
        $$ Hhalf Hown with ⟨Hhalf, Hown⟩
      have hpre : σ.changes <+: (kvOpStep (.txn (txnWireOf t)) σ).changes := by
        rw [hnew]; exact List.prefix_append _ _
      ihave #Hlb := monoListLbOwn_get γh 1 σ.changes $$ Hh
      imod (monoListAuthOwn_update (kvOpStep (.txn (txnWireOf t)) σ).changes hpre) $$ Hh with ⟨Hh, #Hlb2⟩
      have hrl := h0.rev_eq Hσok.1
      have hlen := Hp.2.length_le
      have hroom : σ.rev + 4 ≤ 2 ^ 63 := Hroom
      have hz : sint.Z (W64 ((σ.rev + 1 : Nat) : Int)) = ((σ.rev + 1 : Nat) : Int) := by word
      ihave #Hist := (show monoListLbOwn (GF := GF) γh σ.changes ⊢ _ from
        etcdHist_of_changes (pfxNames γk γh) p σ.changes (by omega)) $$ Hlb
      rw [show txn.underPfx p (mvcc.stateAfter ([] :: σ.changes : mvcc.Log)) = pfxView p σ by
        rw [show ([] :: σ.changes : mvcc.Log) = σ.log from rfl, ← kvs_of_start h0 Hσok.1]; rfl]
      icases Hc with ⟨-, Hc⟩
      imod Hc $$ %(W64 ((σ.rev + 1 : Nat) : Int)) %(pfxView p σ)
        %((runTxn (W64 ((σ.rev + 1 : Nat) : Int)) (pfxView p σ) t).2.1)
        %(pfxView p (kvOpStep (.txn (txnWireOf t)) σ)) %(⟨rfl, hview⟩) [] Hhalf with HPost
      · unfold txnStep
        iframe Hist
        ipureintro
        exact ⟨⟨fun _ => by rw [hz]; omega, by rw [hz]; omega, by rw [hz]; omega, pfxView_wf p σ⟩, rfl, hwr⟩
      ihave Hrest := views_frame ps i σ (kvOpStep (.txn (txnWireOf t)) σ) (views_local Hap.left Hi hf σ) $$ Hrest
      ihave Hqs := viewsV_keep qs σ (kvOpStep (.txn (txnWireOf t)) σ)
        (fun e he => pfxVH_local hf σ e.1 (Hap.across (List.mem_of_getElem? Hi) he).2
          (Hap.across (List.mem_of_getElem? Hi) he).1) $$ Hqs
      have hnext : KVExt σ₀ (kvOpStep (.txn (txnWireOf t)) σ) ∧
          ∀ e ∈ ps ++ qs, PfxChOk e.1 (ok e.1) (kvOpStep (.txn (txnWireOf t)) σ).changes := by
        refine ⟨⟨by rw [hc]; exact Hσok.1.1, by rw [hb]; exact Hσok.1.2.1, Hσok.1.2.2.trans hpre⟩, ?_⟩
        rw [hnew]
        exact pfxChOk_step (ps ++ qs) ok i p γ Hap Hi' σ.changes new hloc
          (fun _ _ c _ => (Hok c).2 trivial) Hσok.2
      imod Hcloses $$ [Hσ Hown Hrest Hqs Hh] with -
      · inext; iexists (kvOpStep (.txn (txnWireOf t)) σ); iframe Hσ Hqs Hh
        isplitl [Hown Hrest]
        · iapply (views_acc ps i p γ Hi (kvOpStep (.txn (txnWireOf t)) σ)).2
          iframe Hown Hrest
        ipureintro; exact hnext
      imodintro
      unfold kvPfxTxnQ
      simp only [hrev, ↓reduceIte]
      iframe Hlb Hlb2 HPost
      ipureintro; exact ⟨Hp.2, Hσok.1⟩

/-- What a linearizable read learns: the state's changes, after `lf`. -/
def kvPfxReadQ (γh : GName) (σ₀ : KVState) (lf : List (List mvcc.Change)) (σ : KVState) : IProp GF :=
  iprop(monoListLbOwn γh σ.changes ∗ ⌜lf <+: σ.changes ∧ KVExt σ₀ σ⌝)

/-- **A client's read of the shared KV** that owns nothing of it. -/
theorem kvPfx_seenAu (γk : KVNames) (p : GoString) (γ γh : GName) (okp : mvcc.Change → Prop) (σ₀ : KVState)
    (lf : List (List mvcc.Change)) :
    kvPfxH (GF := GF) (Gg := hG.goose_globalGS) γk p γ okp γh σ₀ ∗ monoListLbOwn γh lf ⊢
      kvReadAu γk (kvPfxReadQ γh σ₀ lf) := by
  have Hm : (↑kvShareN : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvN := fun x hx =>
    client.kvClientN_mask x (nclose_subseteq client.kvClientN "share" x hx)
  iintro ⟨#Hpfx, #Hlf⟩
  iunfold kvPfxH at Hpfx
  icases Hpfx with ⟨%ps, %qs, %i, %ok, -, #Hsh⟩
  iunfold kvPfxInv at Hsh
  iunfold kvReadAu
  iunfold kvAu
  iintro !>
  iauintro
  unfold atomic_acc
  iinv Hsh with >Hs Hcloses
  icases Hs with ⟨%σ, Hσ, Hviews, Hqs, Hh, %Hσok⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hmask with -
    imod Hcloses $$ [Hσ Hviews Hqs Hh] with -
    · inext; iexists σ; iframe Hσ Hviews Hqs Hh; ipureintro; exact Hσok
    imodintro
    itrivial
  · iintro ⟨Hσ, -⟩
    imod Hmask with -
    ihave %Hp := mono_list_auth_lb_valid (GF := GF) γh 1 σ.changes lf $$ Hh Hlf
    ihave #Hlb := monoListLbOwn_get γh 1 σ.changes $$ Hh
    imod Hcloses $$ [Hσ Hviews Hqs Hh] with -
    · inext; iexists σ; iframe Hσ Hviews Hqs Hh; ipureintro; exact Hσok
    imodintro
    iintro !>
    unfold kvPfxReadQ
    iframe Hlb
    ipureintro; exact ⟨Hp.2, Hσok.1⟩

variable [go_etcd_io.raft.v3.Assumptions]

/-- **A past state of the KV is one of the shared history** (`kvPfxV_past`'s, for `kvPfxH`). -/
theorem kvPfx_past (γk : KVNames) (p : GoString) (γ : GName) (okp : mvcc.Change → Prop) (γh : GName) (σ₀ : KVState)
    (γr : ServerRaftNames) (σ : KVState) :
    ⊢ kvPfxH (GF := GF) (Gg := hG.goose_globalGS) γk p γ okp γh σ₀ -∗ kvInv γr γk -∗ client.kvPast γk σ ={⊤}=∗
      monoListLbOwn γh σ.changes := by
  iintro #Hpfx #Hkv #Hpast
  iunfold kvPfxH at Hpfx
  icases Hpfx with ⟨%ps, %qs, %i, %ok, -, #Hsh⟩
  iunfold kvPfxInv at Hsh
  iinv Hsh with >Hs Hcloses
  icases Hs with ⟨%σ', Hσ, Hps, Hviews, Hh, %Hσok⟩
  imod (client.kvPast_leM γr γk (⊤ \ ↑kvShareN) kvN_share_mask σ σ') $$ Hkv Hpast Hσ with ⟨Hσ, %Hle⟩
  ihave #Hl := monoListLbOwn_get γh 1 σ'.changes $$ Hh
  imod Hcloses $$ [Hσ Hps Hviews Hh] with -
  · inext; iexists σ'; iframe Hσ Hps Hviews Hh; ipureintro; exact Hσok
  imodintro
  iapply (monoListLbOwn_le σ.changes Hle.2.2) $$ Hl

/-- **A past state's revision is positive**, for a cluster whose log starts with a revision. -/
theorem kvPast_rev_pos (γk : KVNames) (h : 1 < γk.log0.length) (σ : KVState) :
    client.kvPast (GF := GF) γk σ ⊢ ⌜1 ≤ σ.rev⌝ := by
  iintro #Hp
  iunfold kvPast at Hp
  icases Hp with ⟨%l, %lt, #Hl, %Hs⟩
  iunfold kvPastLog at Hl
  icases Hl with ⟨%La, -, %Hm⟩
  ipureintro
  have ha := (kvModel_extends γk La).length_le
  rw [Hm] at ha
  rw [Hs, kvStateOf_rev]
  omega

end ghost

end etcd_dist
end EtcdGrove
end Perennial
