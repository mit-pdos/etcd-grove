-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/InvApi.lean` (etc/copy-part.py; rerun it, do not edit).
/-
# Raft's node API over an abstract log: the implementation (2026-10-27)

The definitions behind the node API (`InvNode.lean`; until 2026-10-28 `NodeApiImpl.lean`, behind `NodeApiDraft.lean`) and the proofs of
its laws and specs (`*_impl`), from raft's internals. Once done, the draft's `sorry` bodies are
replaced by these (`notes/decisions.md`, "Raft's node API over an abstract log").

**The ghost state** (`Cluster`): raft's names (`raft`, the commit invariant's namespace
`N .@ "raft"`) and the adapter's own:
- `full`, a monotone list of `LogEntry`: the full committed log (fillers included), its authority
  in the adapter's invariant (`apiInv`), its lower bounds the client's (`isCommittedLogLb`);
- `ops`, a monotone list of `LogEntry`: the committed requested entries (`opsOf`), its authority
  halved between `apiInv` and the client (`ownCommittedOps`);
- `ctxs`, a ghost map `c ↦ (γq, l0)` (persistent elements) of the read contexts the client
  committed, `γq` naming the context's predicate, `l0` a log committed before (2026-10-27:
  `readCtxAfter`); the client holds the authority (`ownReadCtxs`).

The adapter's invariant `apiInv γ N` (at `N .@ "api"`, disjoint from raft's `N .@ "raft"`) holds the
client half of raft's committed log (`rLog`), the authority of `full` at it (as `LogEntry`s) and
half of `ops` at its requested entries, and the client side of raft's registries.
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeCtx
public import Perennial.Proof.context
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvMemstorage
public import Perennial.Ghost.MonoList
public import RaftNoAx.Proof.go_etcd_io.raft.v3.NodeApiVocab
public import RaftNoAx.Spec.go_etcd_io.raft.v3.IsEmptyHardState
public import RaftNoAx.Spec.go_etcd_io.raft.v3.IsEmptySnap
public import RaftNoAx.Spec.go_etcd_io.raft.v3.NewMemoryStorage
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeChan
public import RaftNoAx.Proof.go_etcd_io.raft.v3.ApiVocab
import all RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeChan
import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.Enter
import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.CutWitV
import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.EnterCutDrop
public import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.EnterCutLaws
import RaftNoAx.Proof.go_etcd_io.raft.v3.MsgOutIns

@[expose] public section

-- Build speed: the unused-variables linter cost 0.8s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace ApiImpl

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

/-! ## The abstract state (as in the draft) -/

section pure
variable [GooseExts]

instance LogEntry_countable : Pos.Countable LogEntry :=
  countableOfLeftInverse (fun e : LogEntry => (e.term, e.type, e.data))
    (fun p => ⟨p.1, p.2.1, p.2.2⟩) (fun _ => rfl)

theorem opsOf_append (a b : List LogEntry) : opsOf (a ++ b) = opsOf a ++ opsOf b := by
  unfold opsOf; exact List.filter_append _ _

theorem opsOf_prefix {a b : List LogEntry} (h : a <+: b) : opsOf a <+: opsOf b := by
  obtain ⟨r, rfl⟩ := h
  rw [opsOf_append]
  exact List.prefix_append _ _

theorem opsOf_snoc_filler (l : List LogEntry) (e : LogEntry) (h : e.isFiller ∨ e.isEmptyV2) :
    opsOf (l ++ [e]) = opsOf l := by
  rw [opsOf_append]
  rcases h with h | h <;> simp [opsOf, h]

theorem opsOf_snoc_op (l : List LogEntry) (e : LogEntry) (h : ¬ (e.isFiller ∨ e.isEmptyV2)) :
    opsOf (l ++ [e]) = opsOf l ++ [e] := by
  rw [opsOf_append]
  simp only [not_or] at h
  simp [opsOf, h.1, h.2]

theorem strip_append (a b : List EntryM) : strip (a ++ b) = strip a ++ strip b := by
  unfold strip; exact List.map_append

theorem strip_prefix {a b : List EntryM} (h : a <+: b) : strip a <+: strip b := by
  obtain ⟨r, rfl⟩ := h
  rw [strip_append]
  exact List.prefix_append _ _

theorem strip_length (a : List EntryM) : (strip a).length = a.length := by
  unfold strip; exact List.length_map _

/-- A filler as raft sees it (`Filler`) is one or an empty `ConfChangeV2` as the client does. -/
theorem isFiller_ofEntryM (e : EntryM) :
    ((LogEntry.ofEntryM e).isFiller ∨ (LogEntry.ofEntryM e).isEmptyV2) ↔ Filler e.Type' e.Data' := by
  unfold LogEntry.isFiller LogEntry.isEmptyV2 Filler LogEntry.ofEntryM
  simp only
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, .inl h2⟩
    · exact ⟨h1, .inr h2⟩
  · rintro ⟨h1, h2 | h2⟩
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h1, h2⟩

end pure

/-! ## The cluster's ghost names -/

/-- (2026-11-22, kvraft decision B: `notes/raft-cluster-global.md`) **A node handle**: the node
struct's location and its ghost names. The node-level predicates are over it; `StartNode`/
`RestartNode` return it. Until then a node table in `isCluster` mapped each node location to its
names, which tied the cluster to one heap. -/
structure NodeH [GooseExts] where
  loc : Loc
  names : NodeNames

/-- A cluster's ghost names (see the file header). -/
structure Cluster where
  raft : RaftNames
  full : GName
  ops : GName
  ctxs : GName
  /-- the cluster's term budget (raft's `BudgetNames`) -/
  bud : BudgetNames
  /-- the trivial result predicate the adapter registers its proposals with -/
  trueQ : GName
  /-- (2026-10-27) the nodes' mode (static, or dynamic with its decoder and initial configuration),
  at every `GooseExts` instance (`RNMode.all`), as `RaftNames.reDyn` -/
  mode : (e : GooseExts) → @RNMode e
  /-- (2026-10-27) the cluster's table of its nodes' configuration names; (2026-11-01, durability
  stage I-2: until then one table per id, whose one entry pinned the id's names for good) one ghost
  map for the cluster, keyed by the node object, whose persistent entry names its `NodeNames`'
  `dlm`, `cap`, `ccq`, `cam` and `live` (`nodeTabOk`), so that the node's predicates (`nodeDriver`,
  `nodeConfig`, `deliveredLogLb`, `nodeRunning`, `nodeStopped`) agree on them. Its authority is in
  `nodeTabInv`, which keeps every key a node struct (`n ↦□`): a node's entry is inserted while its
  struct is still owned whole, which makes the key fresh. -/
  nodeTab : GName

/-- A mode at every `GooseExts` instance: `m` at the current one (as `DynCfg.all`). -/
def _root_.Perennial.EtcdGrove.RNMode.all [ext : GooseExts] (m : RNMode) : (e : GooseExts) → @RNMode e := by
  classical
  exact fun e => if h : e = ext then h ▸ m else @RNMode.static e

theorem _root_.Perennial.EtcdGrove.RNMode.all_self [ext : GooseExts] (m : RNMode) : m.all ext = m := by
  unfold RNMode.all; simp

/-! ## The cluster's names (raft-final, 2026-10-29: moved here from `InvApiView.lean`, `DecFold.lean`
and `InvApiDec.lean`, so that `isNode` and `sentMsg` can record `UniNames`) -/

section uninames
variable [GooseExts]

/-- A membership as a `tracker.Config`. -/
def cfgOf (m : Membership) : CfgM :=
  ⟨m.voters, m.votersOutgoing, m.learners, m.learnersNext, m.autoLeave⟩

/-- A `tracker.Config` as a membership. -/
def memOf (c : CfgM) : Membership :=
  ⟨c.incoming, c.outgoing, c.learners, c.learnersNext, c.autoLeave⟩

theorem cfgOf_memOf (c : CfgM) : cfgOf (memOf c) = c := by cases c; rfl

theorem memOf_cfgOf (m : Membership) : memOf (cfgOf m) = m := by cases m; rfl

/-- A membership's `confchange` state: the canonical one (`cfgStateC`). -/
def stOf (m : Membership) : CCState := cfgStateC (cfgOf m)

theorem stOf_cfg (m : Membership) : (stOf m).cfg = cfgOf m := rfl

/-- The draft's `Membership.Valid`: a configuration a node can be in, reachable. -/
def memValid (m : Membership) : Prop := CfgOk (stOf m) ∧ CCGood (stOf m)

/-- The base decoder of a cluster of client decisions: it decides nothing (every decision is the
client's, recorded in the decision map). -/
def noDec : CCDec := fun _ _ => none


/-- What the laws need of the cluster's names: raft's dynamic mode of the base decoder that decides
nothing from `c0` (`noDec`), every data admitted, a registry of the snapshots made, and the client's
decision map `g`. (auth-lease S4, 2026-11-16: no longer snapshots on; the no-snapshot mode,
`RaftNames.reNoSnap`, is the cluster's choice at allocation, L-r1.) -/
def DecNames (γ : Cluster) (c0 : Membership) (g : GName) : Prop :=
  ∃ (h0 : CfgOk (stOf c0)), memValid c0 ∧
    γ.raft.dyn = some (DynCfg.ofFold noDec (stOf c0) h0) ∧
    (∀ L d, γ.raft.reSnapOkRaw L d) ∧ γ.raft.reSnapReg ≠ none ∧
    γ.raft.reDec = some g

/-- The cluster's names, and its nodes' mode the names' (`RNMode.all`); (2026-10-29, stage U11)
the initial membership `confchange.Restore` rebuilds (no id `0`, no staged learner that is an
incoming voter: `Membership.Restorable`, `ConfchangeApi.lean`). -/
def ModeDec (γ : Cluster) (c0 : Membership) (g : GName) : Prop :=
  DecNames γ c0 g ∧ (∃ h0 h1, γ.mode = (RNMode.dyn noDec (stOf c0) h0 h1).all) ∧
    (W64 0 ∉ c0.ids ∧ ∀ k, k ∈ c0.learnersNext → k ∉ c0.voters)

theorem ModeDec.mode {γ : Cluster} {c0 : Membership} {g : GName} (h : ModeDec γ c0 g) :
    ∃ h0 h1, γ.mode inferInstance = RNMode.dyn noDec (stOf c0) h0 h1 := by
  obtain ⟨-, ⟨h0, h1, hm⟩, -⟩ := h
  exact ⟨h0, h1, by rw [hm, RNMode.all_self]⟩

theorem cfgOf_inj {m1 m2 : Membership} (h : cfgOf m1 = cfgOf m2) : m1 = m2 := by
  rw [← memOf_cfgOf m1, h, memOf_cfgOf]

/-- **The names' initial membership and decision map are the cluster's.** -/
theorem ModeDec.uniq {γ : Cluster} {c1 c2 : Membership} {g1 g2 : GName}
    (h1 : ModeDec γ c1 g1) (h2 : ModeDec γ c2 g2) : c1 = c2 ∧ g1 = g2 := by
  obtain ⟨⟨h01, -, hd1, -, -, hg1⟩, -⟩ := h1
  obtain ⟨⟨h02, -, hd2, -, -, hg2⟩, -⟩ := h2
  refine ⟨?_, by rw [hg1] at hg2; exact Option.some.inj hg2⟩
  rw [hd1] at hd2
  have e := congrArg (fun D : DynCfg => D.fold ∅ []) (Option.some.inj hd2)
  simp only [DynCfg.ofFold] at e
  have e' : some (stOf c1).cfg = some (stOf c2).cfg := e
  exact cfgOf_inj (Option.some.inj e')

/-- What a cluster's names say (the `isCluster` of `InvNodeRule`): its nodes in the dynamic mode of
the client's decisions, with snapshots and a registry of them, the storages' certificate registries
in `N`. (2026-11-01, J8a: the snapshot directories the client's, `Cluster.snapLoc`; until then none.) -/
def UniNames (γ : Cluster) (N : Namespace) : Prop :=
  (∃ c0 g, ModeDec γ c0 g) ∧ γ.raft.reCertNs = N ∧
    -- (2026-10-29, stage U5) no empty `ConfChangeV2` in the bootstrap log (it is empty)
    (∀ x ∈ γ.raft.reBoot, ¬ IsEmptyV2 x)

end uninames

section api
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-! ## The client's views of the committed log, and their laws -/

/-- (2026-10-29, stage U5) **What raft told the client of the committed entries `L`**
(persistent): each entry's bytes decode as its type says (`CCDecodes`, from its `entDataIs`), and
each empty `ConfChangeV2` sits at a joint configuration of its prefix (`ev2At`, `noopAu`'s). -/
def cmtFacts (γ : Cluster) (L : List EntryM) : IProp GF :=
  iprop(⌜∀ e ∈ L, CCDecodes e.Type' e.Data'⌝ ∗
    □ ∀ (k : Nat) (e : EntryM), ⌜L[k]? = some e⌝ -∗ ev2At γ.raft (L.take k) e)

instance cmtFacts_persistent (γ : Cluster) (L : List EntryM) :
    Persistent (cmtFacts (GF := GF) γ L) := by
  unfold cmtFacts; infer_instance

instance cmtFacts_timeless (γ : Cluster) (L : List EntryM) :
    Timeless (cmtFacts (GF := GF) γ L) := by
  unfold cmtFacts; infer_instance

/-- ... of a client's view `l` of them. -/
def cmtFactsS (γ : Cluster) (l : List LogEntry) : IProp GF :=
  iprop(∃ L, ⌜strip L = l⌝ ∗ cmtFacts γ L)

instance cmtFactsS_persistent (γ : Cluster) (l : List LogEntry) :
    Persistent (cmtFactsS (GF := GF) γ l) := by
  unfold cmtFactsS; infer_instance

instance cmtFactsS_timeless (γ : Cluster) (l : List LogEntry) :
    Timeless (cmtFactsS (GF := GF) γ l) := by
  unfold cmtFactsS; infer_instance

theorem cmtFacts_nil (γ : Cluster) : ⊢ cmtFacts (GF := GF) γ [] := by
  unfold cmtFacts
  isplitr; · ipureintro; intro e he; simp at he
  imodintro; iintro %k %e %h; simp at h

theorem cmtFacts_take (γ : Cluster) (L : List EntryM) (n : Nat) :
    cmtFacts (GF := GF) γ L ⊢ cmtFacts γ (L.take n) := by
  unfold cmtFacts
  iintro ⟨%H1, #H2⟩
  isplitr; · ipureintro; intro e he; exact H1 e (List.mem_of_mem_take he)
  imodintro
  iintro %k %e %h
  rw [List.getElem?_take] at h
  split at h
  · rename_i hk
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hk)]
    iapply H2 $$ %k %e %h
  · cases h

theorem cmtFacts_snoc (γ : Cluster) (L : List EntryM) (e : EntryM) :
    CCDecodes e.Type' e.Data' →
    ⊢ cmtFacts (GF := GF) γ L -∗ ev2At γ.raft L e -∗ cmtFacts γ (L ++ [e]) := by
  intro Hd
  unfold cmtFacts
  iintro ⟨%H1, #H2⟩ #He
  isplitr
  · ipureintro; intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact H1 x hx
    · simp at hx; subst hx; exact Hd
  imodintro
  iintro %k %x %h
  by_cases hk : k < L.length
  · rw [List.getElem?_append_left hk] at h
    rw [List.take_append_of_le_length (Nat.le_of_lt hk)]
    iapply H2 $$ %k %x %h
  · rw [List.getElem?_append_right (by omega)] at h
    have hk' : k = L.length := by
      have := (List.getElem?_eq_some_iff.mp h).1; simp at this; omega
    subst hk'
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [List.take_left]
    iexact He

theorem cmtFactsS_prefix (γ : Cluster) (L : List EntryM) (l : List LogEntry) (H : l <+: strip L) :
    cmtFacts (GF := GF) γ L ⊢ cmtFactsS γ l := by
  iintro #H
  unfold cmtFactsS
  iexists L.take l.length
  isplitr
  · ipureintro
    obtain ⟨t, ht⟩ := H
    show (L.take l.length).map LogEntry.ofEntryM = l
    rw [List.map_take]
    show (strip L).take l.length = l
    rw [← ht, List.take_left]
  iapply cmtFacts_take γ L l.length $$ H

/-- (2026-10-29, stage U5) A bootstrap log's facts: `ConfChange`s that decode. -/
theorem cmtFacts_bootOk (γ : Cluster) {ps : List w64} {L : List EntryM} (H : BootLogOk ps L) :
    ⊢ cmtFacts (GF := GF) γ L := by
  unfold cmtFacts
  isplitr
  · ipureintro; intro e he
    obtain ⟨k, hk⟩ := List.getElem?_of_mem he
    obtain ⟨-, -, ht, m, hm, -⟩ := H.2.2 k e hk
    exact ⟨fun _ => ⟨_, hm⟩, fun h2 => by rw [ht] at h2; revert h2; word, by rw [ht]; decide⟩
  imodintro
  iintro %k %e %hk
  unfold ev2At
  iintro %Hc
  exfalso
  obtain ⟨-, -, ht, -⟩ := H.2.2 k e hk
  have := Hc.2.2.2; rw [ht] at this; revert this; word

/-- **A lower bound of the committed log**, fillers included (persistent): `l` is empty, or a
prefix of the full log (`full`) whose requested entries are a prefix of the requested entries
(`ops`), shorter than the receipts' bound past the bootstrap log (2026-10-27: every committed
entry's index is covered by a time receipt, `isEntryR_receipt`), with what raft told of its
entries (2026-10-29, stage U5: `cmtFactsS`). -/
def isCommittedLogLb (γ : Cluster) (l : List LogEntry) : IProp GF :=
  iprop(⌜l = []⌝ ∨ (monoListLbOwn γ.full l ∗ monoListLbOwn γ.ops (opsOf l) ∗
    ⌜(l.length : Int) < (receiptBound GF : Int) + γ.raft.reBoot.length⌝ ∗ cmtFactsS γ l))

/-- **The committed requested entries, the client's** (exclusive): half of `ops`' authority, and
a committed log whose requested entries they are. -/
def ownCommittedOps (γ : Cluster) (ops : List LogEntry) : IProp GF :=
  iprop(monoListAuthOwn γ.ops (1 : Qp).half ops ∗ ∃ l, isCommittedLogLb γ l ∗ ⌜opsOf l = ops⌝)

instance isCommittedLogLb_persistent (γ : Cluster) (l : List LogEntry) :
    Persistent (isCommittedLogLb (GF := GF) γ l) := by
  unfold isCommittedLogLb; infer_instance

instance isCommittedLogLb_timeless (γ : Cluster) (l : List LogEntry) :
    Timeless (isCommittedLogLb (GF := GF) γ l) := by
  unfold isCommittedLogLb; infer_instance

instance ownCommittedOps_timeless (γ : Cluster) (ops : List LogEntry) :
    Timeless (ownCommittedOps (GF := GF) γ ops) := by
  unfold ownCommittedOps; infer_instance

theorem ownCommittedOps_get_lb_impl (γ : Cluster) (ops : List LogEntry) :
    ownCommittedOps (GF := GF) γ ops ⊢
      ownCommittedOps γ ops ∗ ∃ l, isCommittedLogLb γ l ∗ ⌜opsOf l = ops⌝ := by
  unfold ownCommittedOps
  iintro ⟨Ha, %l, #Hl, %Hops⟩
  iframe Ha
  isplitl []
  · iexists l; iframe Hl; ipureintro; exact Hops
  · iexists l; iframe Hl; ipureintro; exact Hops

theorem ownCommittedOps_lb_prefix_impl (γ : Cluster) (ops l : List LogEntry) :
    ownCommittedOps (GF := GF) γ ops ∗ isCommittedLogLb γ l ⊢ ⌜opsOf l <+: ops⌝ := by
  unfold ownCommittedOps isCommittedLogLb
  iintro ⟨⟨Ha, -⟩, (%Hnil | ⟨-, #Hlb, -⟩)⟩
  · ipureintro; subst Hnil; exact List.nil_prefix
  icases mono_list_auth_lb_valid $$ Ha Hlb with %H
  ipureintro; exact H.2

theorem isCommittedLogLb_nil_impl (γ : Cluster) : ⊢ isCommittedLogLb (GF := GF) γ [] := by
  unfold isCommittedLogLb
  ileft; ipureintro; rfl

theorem isCommittedLogLb_mono_impl (γ : Cluster) (l1 l2 : List LogEntry) :
    l1 <+: l2 → isCommittedLogLb (GF := GF) γ l2 ⊢ isCommittedLogLb γ l1 := by
  intro Hp
  unfold isCommittedLogLb
  iintro (%Hnil | ⟨#H1, #H2, %Hb, #Hcf⟩)
  · ileft; ipureintro; subst Hnil; exact List.prefix_nil.mp Hp
  iright
  isplitl []
  · iapply monoListLbOwn_le _ Hp $$ H1
  isplitl []
  · iapply monoListLbOwn_le _ (opsOf_prefix Hp) $$ H2
  isplitl []
  · ipureintro; have := Hp.length_le; omega
  iunfold cmtFactsS at Hcf
  icases Hcf with ⟨%L, %HL, #Hc⟩
  iapply cmtFactsS_prefix γ L l1 (by rw [HL]; exact Hp) $$ Hc

theorem isCommittedLogLb_agree_impl (γ : Cluster) (l1 l2 : List LogEntry) :
    isCommittedLogLb (GF := GF) γ l1 ∗ isCommittedLogLb γ l2 ⊢ ⌜l1 <+: l2 ∨ l2 <+: l1⌝ := by
  unfold isCommittedLogLb
  iintro ⟨(%H1 | ⟨#H1, -⟩), (%H2 | ⟨#H2, -⟩)⟩
  · ipureintro; subst H1; exact .inl List.nil_prefix
  · ipureintro; subst H1; exact .inl List.nil_prefix
  · ipureintro; subst H2; exact .inr List.nil_prefix
  iapply mono_list_lb_valid $$ H1 H2

end api

/-! ## The adapter's invariant -/

section inv
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- The adapter's invariant's namespace, beside raft's (`N .@ "raft"`). -/
def apiN (N : Namespace) : Namespace := N .@ "api"

theorem apiN_sub_raft (N : Namespace) : (↑(apiN N) : CoPset) ⊆ ⊤ \ ↑(N .@ "raft") :=
  mask_ndot_ne' N "api" "raft" (by decide)

theorem mask_api_raft (N : Namespace) :
    (⊤ \ ↑N : CoPset) ⊆ (⊤ \ ↑(N .@ "raft")) \ ↑(apiN N) :=
  mask_diff_ndot2 N "raft" "api"

theorem apiN_sub (N : Namespace) {E : CoPset} (HE : ↑N ⊆ E) : (↑(apiN N) : CoPset) ⊆ E :=
  fun p hp => HE p (nclose_subseteq N "api" p hp)

theorem raftN_sub (N : Namespace) {E : CoPset} (HE : ↑N ⊆ E) :
    (↑(N .@ "raft") : CoPset) ⊆ E :=
  fun p hp => HE p (nclose_subseteq N "raft" p hp)

/-- A read context's result predicate, as raft's read records it: the context's predicate `Q` of
the requested entries of the log. -/
def qrOf (Q : List LogEntry → IProp GF) (L : List EntryM) : IProp GF := Q (opsOf (strip L))

/-- **A read context deposited in raft** (the part under a later): committed (`γ.ctxs`) to the
predicate `Q` (named `γq`), its read deposited with the result predicate `qrOf Q`. -/
def readDep (γ : Cluster) (c : List w8) : IProp GF :=
  iprop(∃ (γq : GName) (l0 : List LogEntry) (Q : List LogEntry → IProp GF),
    c ↪[γ.ctxs]□ ((γq, l0) : GName × List LogEntry) ∗
    savedPredOwn γq DFrac.discard Q ∗ isRead γ.raft c (qrOf Q))

instance readDep_persistent (γ : Cluster) (c : List w8) : Persistent (readDep (GF := GF) γ c) := by
  unfold readDep; infer_instance

/-- **A read context deposited in raft** (timeless): its entry in `γ.ctxs` and raft's record,
deposited at a committed log at least as long as the one the context was committed after. -/
def readKey (γ : Cluster) (c : List w8) : IProp GF :=
  iprop(∃ (γq : GName) (l0 : List LogEntry) (Lc : List EntryM),
    c ↪[γ.ctxs]□ ((γq, l0) : GName × List LogEntry) ∗ readReq γ.raft c Lc ∗
    ⌜l0.length ≤ Lc.length⌝)

instance readKey_persistent (γ : Cluster) (c : List w8) : Persistent (readKey (GF := GF) γ c) := by
  unfold readKey; infer_instance

instance readKey_timeless (γ : Cluster) (c : List w8) : Timeless (readKey (GF := GF) γ c) := by
  unfold readKey readReq; infer_instance

/-- The entries of a committed log are at their positions. -/
def IdxOk (L : List EntryM) : Prop :=
  ∀ (k : Nat) (e : EntryM), L[k]? = some e → uint.Z e.Index' = (k : Int) + 1

theorem IdxOk_snoc {L : List EntryM} {e : EntryM} (H : IdxOk L)
    (He : uint.Z e.Index' = (L.length : Int) + 1) : IdxOk (L ++ [e]) := by
  intro k e' Hk
  by_cases hk : k < L.length
  · rw [List.getElem?_append_left hk] at Hk; exact H k e' Hk
  · have hk' : k = L.length := by
      have := (List.getElem?_eq_some_iff.mp Hk).1; simp at this; omega
    subst hk'
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at Hk
    simp at Hk; subst Hk; exact He

/-- The keys the adapter registered (and the boot entries'), each with the trivial predicate. -/
def freshOk (γ : Cluster) (F : GMap (List w8) Unit) : IProp GF :=
  iprop(□ ∀ k : List w8, ⌜F !! k = some ()⌝ -∗ propIsAt γ.raft k γ.trueQ)

instance freshOk_persistent (γ : Cluster) (F : GMap (List w8) Unit) :
    Persistent (freshOk (GF := GF) γ F) := by
  unfold freshOk; infer_instance

instance freshOk_timeless (γ : Cluster) (F : GMap (List w8) Unit) :
    Timeless (freshOk (GF := GF) γ F) := by
  unfold freshOk; infer_instance

/-- The read contexts the adapter deposited in raft, or (antithesis parity B1) lent (`RL`). -/
def rdFreshOk (γ : Cluster) (RF : GMap (List w8) Unit) (RL : GMap (List w8) GName) : IProp GF :=
  iprop(□ ∀ c : List w8, ⌜RF !! c = some ()⌝ -∗ readDep γ c ∨ ⌜(RL !! c).isSome⌝)

/-- ... their timeless part; a lent context's entry in `ctxs`. -/
def rdKeys (γ : Cluster) (RF : GMap (List w8) Unit) (RL : GMap (List w8) GName) : IProp GF :=
  iprop(□ ∀ c : List w8, ⌜RF !! c = some ()⌝ -∗ readKey γ c ∨
    (⌜(RL !! c).isSome⌝ ∗ ∃ γq : GName, c ↪[γ.ctxs]□ ((γq, []) : GName × List LogEntry)))

instance rdKeys_persistent (γ : Cluster) (RF : GMap (List w8) Unit) (RL : GMap (List w8) GName) :
    Persistent (rdKeys (GF := GF) γ RF RL) := by
  unfold rdKeys; infer_instance

instance rdKeys_timeless (γ : Cluster) (RF : GMap (List w8) Unit) (RL : GMap (List w8) GName) :
    Timeless (rdKeys (GF := GF) γ RF RL) := by
  unfold rdKeys; infer_instance

instance rdFreshOk_persistent (γ : Cluster) (RF : GMap (List w8) Unit) (RL : GMap (List w8) GName) :
    Persistent (rdFreshOk (GF := GF) γ RF RL) := by
  unfold rdFreshOk; infer_instance

/-- (antithesis parity B1) **The lent read contexts** (`api_read_lend`): each `c` whose fresh token a
client holding the contexts' authority took for its own deposit (a `RawNode`'s `ReadIndex`), in `ctxs`
at a name `γq` whose saved predicate the invariant owns whole: no `isReadCtx` of `c` exists
(`rdLent_ctx_absurd`), so the adapter never needs that deposit's predicate. -/
def rdLent (γ : Cluster) (RL : GMap (List w8) GName) : IProp GF :=
  iprop([∗map] c ↦ γq ∈ RL, c ↪[γ.ctxs]□ ((γq, []) : GName × List LogEntry) ∗
    savedPredOwn γq (DFrac.own 1) (fun (_ : List LogEntry) => iprop(True)))

/-- **The adapter's invariant** (see the file header). -/
def apiInvBody (γ : Cluster) : IProp GF :=
  iprop(∃ (L : List EntryM) (F RF : GMap (List w8) Unit) (RL : GMap (List w8) GName),
    rLog γ.raft L ∗ ⌜IdxOk L ∧ (L.length : Int) < (receiptBound GF : Int) + γ.raft.reBoot.length⌝ ∗
    monoListAuthOwn γ.full 1 (strip L) ∗ monoListAuthOwn γ.ops (1 : Qp).half (opsOf (strip L)) ∗
    ghostMapAuth γ.raft.reFresh 1 F ∗ freshOk γ F ∗ cmtFacts γ L ∗
    ghostMapAuth γ.raft.reRdFresh 1 RF ∗ rdKeys γ RF RL ∗ rdFreshOk γ RF RL ∗ rdLent γ RL)

def apiInv (γ : Cluster) (N : Namespace) : IProp GF := inv (apiN N) (apiInvBody γ)

instance apiInv_persistent (γ : Cluster) (N : Namespace) : Persistent (apiInv (GF := GF) γ N) := by
  unfold apiInv; infer_instance

/-- (antithesis parity B1) A lent context has no predicate of the client's: its name's saved
predicate is the invariant's, whole. -/
theorem rdLent_ctx_absurd (γ : Cluster) (RL : GMap (List w8) GName) (c : List w8) (γq : GName)
    (l0 : List LogEntry) (Q : List LogEntry → IProp GF) (h : (RL !! c).isSome = true) :
    ⊢ ▷ rdLent (GF := GF) γ RL -∗ c ↪[γ.ctxs]□ ((γq, l0) : GName × List LogEntry) -∗
      savedPredOwn γq DFrac.discard Q -∗ ▷ ⌜False⌝ := by
  obtain ⟨γ2, h2⟩ := Option.isSome_iff_exists.mp h
  iintro HRL #Hel #Hsp
  unfold rdLent
  inext
  icases (BigSepM.bigSepM_lookup_acc (Φ := fun c γq =>
      iprop(c ↪[γ.ctxs]□ ((γq, []) : GName × List LogEntry) ∗
        savedPredOwn (GF := GF) γq (DFrac.own 1) (fun (_ : List LogEntry) => iprop(True)))) h2).1
    $$ HRL with ⟨⟨#Hel2, Hsp2⟩, -⟩
  ihave %Hag := ghostMapElem_agree $$ Hel Hel2
  simp only [Prod.mk.injEq] at Hag
  obtain ⟨rfl, -⟩ := Hag
  ihave ⟨%Hv, -⟩ := saved_pred_valid_2 γq (DFrac.own 1) DFrac.discard _ Q ([] : List LogEntry) $$ Hsp2 Hsp
  exfalso
  have := DFrac.valid_own_op_discard.1 Hv
  simp at this

/-- **The cluster's invariants**: raft's, in `N .@ "raft"`, and the adapter's. (out_size C3) It
records the allocation's premises on the bound on proposed data (`maxData`): at most `2^31`, and met
by the bootstrap log's entries; a node reads them (`certLink`) to size the entries it builds from
proposals and from the bootstrap log. -/
def clusterInv (γ : Cluster) (N : Namespace) : IProp GF :=
  iprop(⌜γ.raft.reNs = N .@ "raft"⌝ ∗ raftCommitInv γ.raft ∗ apiInv γ N ∗
    savedPredOwn γ.trueQ DFrac.discard (fun _ : List EntryM => iprop(True : IProp GF)) ∗
    ⌜∀ b, γ.raft.maxData = some b → b ≤ 2 ^ 31 ∧ ∀ e ∈ γ.raft.reBoot, e.Data'.length ≤ b⌝)

instance clusterInv_persistent (γ : Cluster) (N : Namespace) :
    Persistent (clusterInv (GF := GF) γ N) := by
  unfold clusterInv; infer_instance

/-- (raft-final, 2026-10-29, U7: the design's §2.9) **The read-credit exchange** (persistent): an
invariant in `N .@ "rdpool"` trading the time receipts that came in (`⧗ k`) for read credits
(`rdCred`) left, `k + c` at least `2^64 - 2` (the credits `cluster_alloc` allocated, which it no
longer hands out). `node.ReadIndex` and a stepped `MsgReadIndex` mint their credit from a receipt
of their own (`rdPool_mint`): no client-supplied read credit (until then `readCredit γ`,
`cluster_alloc`'s `readCredits γ (2^64-2)`). Credits never exceed `rdCredInv`'s bound. (Phase 2, 2026-10-29) It records `cluster_alloc`'s premise
`receiptBound GF ≤ 2^64 - 2`, which `rdPool_mint` needs, so the node's specs need no premise of
their own. -/
def rdPool (γ : Cluster) (N : Namespace) : IProp GF :=
  iprop(⌜receiptBound GF ≤ 2 ^ 64 - 2⌝ ∗
    inv (N .@ "rdpool") iprop(∃ (k c : Nat), ⧗ k ∗ rdCred γ.raft c ∗ ⌜2 ^ 64 - 2 ≤ k + c⌝))

instance rdPool_persistent (γ : Cluster) (N : Namespace) :
    Persistent (rdPool (GF := GF) γ N) := by
  unfold rdPool; infer_instance

private instance rdCred_timeless' (γ : RaftNames) (n : Nat) : Timeless (rdCred (GF := GF) γ n) := by
  unfold rdCred; infer_instance

/-- (raft-final, 2026-10-29, U7: the design's §2.9) **A read credit for a time receipt**:
`receipt_add_one_lt` bounds the receipts in (`k + 1 < receiptBound ≤ 2^64 - 2`), so at least two
credits are left; one comes out. -/
theorem rdPool_mint (γ : Cluster) (N : Namespace) (E : CoPset) :
    ↑(N .@ "rdpool") ⊆ E →
    ⊢ rdPool (GF := GF) γ N -∗ ⧗ 1 ={E}=∗ rdCred γ.raft 1 := by
  intro HE
  unfold rdPool
  iintro ⟨%Hb, #Hinv⟩ H1
  iinv Hinv with ⟨%k, %c, >Hk, >Hc, >%Hkc⟩ Hclose
  icases receipt_add_one_lt k $$ [H1 Hk] with ⟨%Hlt, Hk⟩
  · iframe
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  icases (rdCred_split γ.raft c' 1).1 $$ Hc with ⟨Hc, H1⟩
  imod Hclose $$ [Hk Hc] with -
  · inext
    iexists k + 1, c'
    iframe Hk Hc
    ipureintro
    omega
  imodintro
  iexact H1

/-! ### Raft's standing update, from the adapter's invariant -/

/-- **The standing update for the fillers**: the full log grows by the filler, the requested
entries do not. -/
theorem api_noopAu (γ : Cluster) (N : Namespace) (HN : γ.raft.reNs = N .@ "raft") :
    ⊢ apiInv (GF := GF) γ N -∗ noopAu γ.raft := by
  iintro #Hinv
  unfold noopAu
  imodintro
  iauintro
  unfold atomic_acc apiInv apiInvBody
  have Hsub : (↑(apiN N) : CoPset) ⊆ ⊤ \ ↑(raftN γ.raft) := by
    unfold raftN; rw [HN]; exact apiN_sub_raft N
  iinv Hinv with ⟨%L, %F, %RF, %RL, >HrL, >%Hidx, >Hfull, >Hops, >HF, >#HFok, >#Hcf, >HRF, >#HRk, #HRFok, HRL⟩ Hclose
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑(raftN γ.raft)) \ ↑(apiN N) from
    Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists L
  iframe HrL
  isplit
  · iintro HrL
    imod Hclose2 with -
    imod Hclose $$ [HrL Hfull Hops HF HRF HRL] with -
    · inext
      iexists L, F, RF, RL
      iframe HrL Hfull Hops HF HFok Hcf HRF HRk HRFok HRL
      ipureintro; exact Hidx
    imodintro
    iempintro
  · iintro %e ⟨HrL, #He, #Hev, %HeIdx⟩
    imod Hclose2 with -
    iunfold entDataIs at He
    iunfold propDataIs at He
    icases He with %Hfill
    ihave #Hcf' := cmtFacts_snoc γ L e Hfill.2 $$ Hcf Hev
    have Hf : (LogEntry.ofEntryM e).isFiller ∨ (LogEntry.ofEntryM e).isEmptyV2 :=
      (isFiller_ofEntryM e).2 Hfill.1
    imod monoListAuthOwn_update_app [LogEntry.ofEntryM e] $$ Hfull with ⟨Hfull, -⟩
    have Hstrip : strip (L ++ [e]) = strip L ++ [LogEntry.ofEntryM e] := by
      rw [strip_append]; rfl
    imod Hclose $$ [HrL Hfull Hops HF HRF HRL] with -
    · inext
      iexists L ++ [e], F, RF, RL
      rw [Hstrip, opsOf_snoc_filler _ _ Hf]
      iframe HrL Hfull Hops HF HFok Hcf' HRF HRk HRFok HRL
      ipureintro
      refine ⟨IdxOk_snoc Hidx.1 HeIdx.1, ?_⟩
      have := HeIdx.2; simp only [List.length_append, List.length_singleton]; push_cast; omega
    imodintro
    itrivial

end inv

/-! ## Read contexts -/

section ctx
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- **The read contexts, the client's**: the authority of `ctxs`, whose domain is `U`. -/
def ownReadCtxs (γ : Cluster) (U : GSet (List w8)) : IProp GF :=
  iprop(∃ M : GMap (List w8) (GName × List LogEntry), ghostMapAuth γ.ctxs 1 M ∗
    ⌜∀ c, c ∈ U ↔ c ∈ M⌝)

instance ownReadCtxs_timeless (γ : Cluster) (U : GSet (List w8)) :
    Timeless (ownReadCtxs (GF := GF) γ U) := by
  unfold ownReadCtxs; infer_instance

/-- The update a read context is committed with. -/
def ctxAu (γ : Cluster) (N : Namespace) (Q : List LogEntry → IProp GF) : IProp GF :=
  iprop(□ AU <{ ∃∃ (ops : List LogEntry), ownCommittedOps γ ops }> @ ⊤ \ ↑N, ∅
           <{ ownCommittedOps γ ops, COMM □ Q ops }>)

instance ctxAu_persistent (γ : Cluster) (N : Namespace) (Q : List LogEntry → IProp GF) :
    Persistent (ctxAu (GF := GF) γ N Q) := by
  unfold ctxAu; infer_instance

/-- **The read context `c` is committed to `Q`**: its entry in `ctxs`, naming `Q` and a log `l0`
committed before, and the update. -/
def isReadCtx (γ : Cluster) (N : Namespace) (c : List w8) (Q : List LogEntry → IProp GF) :
    IProp GF :=
  iprop(∃ (γq : GName) (l0 : List LogEntry), c ↪[γ.ctxs]□ ((γq, l0) : GName × List LogEntry) ∗
    savedPredOwn γq DFrac.discard Q ∗ ctxAu γ N Q ∗ isCommittedLogLb γ l0)

/-- **The context `c` was committed after the log `l0` was** (the draft's `readCtxAfter`). -/
def readCtxAfter (γ : Cluster) (_N : Namespace) (c : List w8) (l0 : List LogEntry) : IProp GF :=
  iprop(∃ γq : GName, c ↪[γ.ctxs]□ ((γq, l0) : GName × List LogEntry))

instance readCtxAfter_persistent (γ : Cluster) (N : Namespace) (c : List w8) (l0 : List LogEntry) :
    Persistent (readCtxAfter (GF := GF) γ N c l0) := by
  unfold readCtxAfter; infer_instance

instance isReadCtx_persistent (γ : Cluster) (N : Namespace) (c : List w8)
    (Q : List LogEntry → IProp GF) : Persistent (isReadCtx (GF := GF) γ N c Q) := by
  unfold isReadCtx; infer_instance

theorem readCtx_commit_after_impl (γ : Cluster) (N : Namespace) (U : GSet (List w8))
    (c : List w8) (Q : List LogEntry → IProp GF) (l0 : List LogEntry) :
    c ∉ U →
    ownReadCtxs (GF := GF) γ U ∗ isCommittedLogLb γ l0 ∗
      □ AU <{ ∃∃ (ops : List LogEntry), ownCommittedOps γ ops }> @ ⊤ \ ↑N, ∅
           <{ ownCommittedOps γ ops, COMM □ Q ops }> ⊢
    |==> (ownReadCtxs γ (insert c U) ∗ isReadCtx γ N c Q ∗ readCtxAfter γ N c l0) := by
  intro Hc
  unfold ownReadCtxs isReadCtx ctxAu readCtxAfter
  iintro ⟨⟨%M, HM, %HU⟩, #Hl0, #Hau⟩
  have HMc : M !! c = none := by
    have h : ¬ c ∈ M := fun h => Hc ((HU c).mpr h)
    cases hM : M !! c with
    | none => rfl
    | some v => exact absurd (show c ∈ M from by show (M.lookup c).isSome = true; rw [hM]; rfl) h
  imod saved_pred_alloc Q DFrac.discard trivial with ⟨%γq, #Hsp⟩
  imod ghost_map_insert_persist c ((γq, l0) : GName × List LogEntry) HMc $$ HM with ⟨HM, #Hel⟩
  imodintro
  isplitl [HM]
  · iexists _
    iframe HM
    ipureintro
    intro c'
    rw [GMap.elem_of_insert_set]
    have := GMap.lookup_insert_is_Some M c c' ((γq, l0) : GName × List LogEntry)
    change _ ↔ ((<[c := ((γq, l0) : GName × List LogEntry)]> M) !! c').isSome = true
    constructor
    · rintro (h | h)
      · subst h; exact this.2 (.inl rfl)
      · by_cases e : c = c'
        · exact this.2 (.inl e)
        · exact this.2 (.inr ⟨e, (HU c').mp h⟩)
    · intro h
      rcases this.1 h with e | ⟨-, h⟩
      · exact .inl e.symm
      · exact .inr ((HU c').mpr h)
  isplitl []
  · iexists γq, l0
    iframe Hel Hsp Hau Hl0
  · iexists γq
    iframe Hel

theorem readCtx_commit_impl (γ : Cluster) (N : Namespace) (U : GSet (List w8)) (c : List w8)
    (Q : List LogEntry → IProp GF) :
    c ∉ U →
    ownReadCtxs (GF := GF) γ U ∗
      □ AU <{ ∃∃ (ops : List LogEntry), ownCommittedOps γ ops }> @ ⊤ \ ↑N, ∅
           <{ ownCommittedOps γ ops, COMM □ Q ops }> ⊢
    |==> (ownReadCtxs γ (insert c U) ∗ isReadCtx γ N c Q) := by
  intro Hc
  iintro ⟨HU, #Hau⟩
  imod readCtx_commit_after_impl γ N U c Q [] Hc $$ [HU] with ⟨HU, #Hr, -⟩
  · iframe HU Hau
    iapply isCommittedLogLb_nil_impl
  imodintro
  iframe HU Hr

end ctx

/-! ## A new cluster -/

section boot
variable [GooseExts]

theorem ofEntryM_toEntryM (idx : w64) (e : LogEntry) : LogEntry.ofEntryM (e.toEntryM idx) = e := by
  cases e; rfl

theorem toEntries_length (l : List LogEntry) (base : Nat) :
    (LogEntry.toEntries l base).length = l.length := by
  unfold LogEntry.toEntries; exact List.length_mapIdx

theorem toEntries_getElem? (l : List LogEntry) (base k : Nat) :
    (LogEntry.toEntries l base)[k]? = (l[k]?).map (LogEntry.toEntryM (W64 (base + k + 1))) := by
  unfold LogEntry.toEntries; rw [List.getElem?_mapIdx]

theorem strip_toEntries (l : List LogEntry) (base : Nat) :
    strip (LogEntry.toEntries l base) = l := by
  apply List.ext_getElem?
  intro k
  unfold strip
  rw [List.getElem?_map, toEntries_getElem?]
  cases l[k]? <;> simp [ofEntryM_toEntryM]

/-- A raft log whose entries are at the indices after `base` is the Go entries of what the client
sees of it. -/
theorem toEntries_strip (L : List EntryM) (base : Nat)
    (H : ∀ (k : Nat) (e : EntryM), L[k]? = some e → uint.Z e.Index' = ((base + k + 1 : Nat) : Int)) :
    LogEntry.toEntries (strip L) base = L := by
  apply List.ext_getElem?
  intro k
  rw [toEntries_getElem?]
  unfold strip
  rw [List.getElem?_map]
  cases hk : L[k]? with
  | none => rfl
  | some e =>
    have hi := H k e hk
    simp only [Option.map_some]
    congr 1
    cases e with
    | mk t i ty d =>
      simp only [LogEntry.toEntryM, LogEntry.ofEntryM, EntryM.mk.injEq, and_true, true_and]
      simp only at hi
      apply word.unsigned_inj
      rw [hi]
      have := word.unsigned_range i
      word

theorem opsOf_eq_self (l : List LogEntry) (H : ∀ e ∈ l, ¬ e.isFiller ∧ ¬ e.isEmptyV2) :
    opsOf l = l := by
  unfold opsOf
  rw [List.filter_eq_self]
  intro e he
  simp [(H e he).1, (H e he).2]

theorem BootLog_ok {ps : List w64} {ctxs : List (List w8)} {boot : List LogEntry}
    (H : BootLog ps ctxs boot) : BootLogOk ps (LogEntry.toEntries boot 0) := by
  obtain ⟨Hl, Hb, Hk⟩ := H
  refine ⟨by rw [toEntries_length, Hl], by rw [toEntries_length]; exact Hb, fun k e He => ?_⟩
  rw [toEntries_getElem?] at He
  cases hb : boot[k]? with
  | none => rw [hb] at He; cases He
  | some e0 =>
    rw [hb] at He
    simp only [Option.map_some, Option.some.injEq] at He
    subst He
    obtain ⟨id, ctx, Hid, -, Ht, Hty, Hm⟩ := Hk k e0 hb
    have hk : k < boot.length := (List.getElem?_eq_some_iff.mp hb).1
    refine ⟨Ht, ?_, Hty, ⟨⟨W32 0, id, ctx, W64 0⟩, Hm, rfl, Hid⟩⟩
    show uint.Z (W64 ((0 + k + 1 : Nat) : Int)) = _
    have : ((0 + k + 1 : Nat) : Int) < 2 ^ 64 := by omega
    rw [uint_Z_W64 _ (by omega) this]
    push_cast; omega

theorem BootLog_opsOf {ps : List w64} {ctxs : List (List w8)} {boot : List LogEntry}
    (H : BootLog ps ctxs boot) : opsOf boot = boot := by
  apply opsOf_eq_self
  intro e he
  obtain ⟨k, hk⟩ := List.getElem?_of_mem he
  obtain ⟨-, -, -, -, -, Hty, -⟩ := H.2.2 k e hk
  refine ⟨?_, ?_⟩ <;> rintro ⟨-, h⟩ <;> rw [Hty] at h <;>
    have := congrArg (fun x : w32 => uint.Z x) h <;> revert this <;> decide

theorem BootLog_idx {ps : List w64} {ctxs : List (List w8)} {boot : List LogEntry}
    (H : BootLog ps ctxs boot) : IdxOk (LogEntry.toEntries boot 0) := by
  intro k e He
  have Hok := BootLog_ok H
  exact (Hok.2.2 k e He).2.1

/-- The fresh-data tokens of the keys of `L` (raft's `bootFreshFrom`). -/
theorem bootFreshFrom_lookup (F : GMap (List w8) Unit) (L : List EntryM) (k : List w8) :
    (bootFreshFrom F L) !! k = some () →
    F !! k = some () ∨ ∃ e ∈ L, entKey e.Type' e.Data' = k := by
  induction L generalizing F with
  | nil => intro h; exact .inl h
  | cons e L ih =>
    intro h
    rcases ih (Std.insert F (entKey e.Type' e.Data') ()) h with h1 | ⟨e', he', hk⟩
    · have h1' : (<[entKey e.Type' e.Data' := ()]> F) !! k = some () := h1
      rw [GMap.lookup_insert_Some] at h1'
      rcases h1' with ⟨hk, -⟩ | ⟨-, h⟩
      · exact .inr ⟨e, List.mem_cons_self .., hk⟩
      · exact .inl h
    · exact .inr ⟨e', List.mem_cons_of_mem _ he', hk⟩

end boot

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- A set of distinct elements, as a list. -/
theorem bigSepM_listToSet (Φ : w64 → IProp GF) (ps : List w64) (Hnd : ps.Nodup) :
    ([∗map] id ↦ _u ∈ toMap (GMap.listToSet ps), Φ id) ⊢ [∗list] id ∈ ps, Φ id := by
  induction ps with
  | nil =>
    iintro -
    iapply (BigSepL.bigSepL_nil (Φ := fun _ id => Φ id)).2
    iempintro
  | cons p ps ih =>
    rw [List.nodup_cons] at Hnd
    have Hnone : (GMap.listToSet ps) !! p = none := by
      cases h : (GMap.listToSet ps) !! p with
      | none => rfl
      | some u =>
        exfalso; apply Hnd.1
        rw [← GMap.elem_of_list_to_set]
        show ((GMap.listToSet ps).lookup p).isSome = true
        show ((GMap.listToSet ps) !! p).isSome = true
        rw [h]; rfl
    rw [show toMap (GMap.listToSet (p :: ps)) =
      (Std.insert (GMap.listToSet ps : GMap w64 Unit) p () : GMap w64 Unit) from rfl]
    iintro H
    icases (BigSepM.bigSepM_insert (Φ := fun id (_u : Unit) => Φ id) Hnone).1 $$ H with ⟨Hp, H⟩
    iapply (BigSepL.bigSepL_cons (Φ := fun _ id => Φ id)).2
    iframe Hp
    iapply ih Hnd.2 $$ H

/-- The snapshots' data the cluster admits, as raft's names keep it (`RaftNames.reSnapOkRaw`, of
bootstrap entries): the client's predicate of the entries as it sees them. -/
def sokOf (snapOk : List LogEntry → List w8 → Prop) : List BootEntry → List w8 → Prop :=
  fun B d => snapOk (B.map fun b => (⟨b.term, b.type, b.data⟩ : LogEntry)) d

theorem reSnapOk_sokOf (γr : RaftNames) (so : List LogEntry → List w8 → Prop)
    (h : γr.reSnapOkRaw = sokOf so) (L : List EntryM) (d : List w8) :
    γr.reSnapOk L d ↔ so (strip L) d := by
  unfold RaftNames.reSnapOk; rw [h]; unfold sokOf strip; rw [List.map_map]; rfl

/-- What raft's names say of a static cluster of the voters `vs` in the namespace `N`, taking
snapshots whose data satisfy `snapOk`: the voters, the static mode, snapshots and leader transfer on,
no snapshot directory, the certificates' namespace `N`, the tracked bound (if any) the voters. -/
def StaticNames (γ : Cluster) (N : Namespace) (vs : List w64)
    (snapOk : List LogEntry → List w8 → Prop) : Prop :=
  γ.raft.reCfg = GMap.listToSet vs ∧ γ.raft.reDyn = none ∧ γ.raft.reNoSnap = false ∧
  γ.raft.reSnapOkRaw = sokOf snapOk ∧ γ.mode = RNMode.static.all ∧
  γ.raft.reSnapLoc = (fun _ => none) ∧ γ.raft.reCertNs = N ∧ γ.raft.reSnapReg = none ∧
  (γ.raft.reTracked = none ∨ γ.raft.reTracked = some (GMap.listToSet vs)) ∧
  vs ≠ [] ∧ vs.Nodup ∧ W64 0 ∉ vs ∧ (vs.length : Int) ≤ 2 ^ 62

/-- The client's part of a new cluster, built in raft's allocation (`allocClientGen`). -/
def allocOut (N : Namespace) (boot : List LogEntry) (bud : BudgetNames) (md : RNMode)
    (tab : GName) (γr : RaftNames) : IProp GF :=
  iprop(∃ γ : Cluster, ⌜γ.raft = γr ∧ γ.bud = bud ∧ γ.mode = md.all ∧ γ.nodeTab = tab⌝ ∗
    savedPredOwn γ.trueQ DFrac.discard (fun _ : List EntryM => iprop(True : IProp GF)) ∗ apiInv γ N ∗ ownCommittedOps γ boot ∗ ownReadCtxs γ ∅ ∗
    -- (2026-10-30, stage R5) the bootstrap log committed
    isCommittedLogLb γ boot)

/-- The adapter's part of raft's allocation: its ghost state and invariant, raft's standing update
from it. -/
theorem api_alloc_client (N : Namespace) (E : CoPset) (cfg : GSet w64) (ps : List w64)
    (ctxs : List (List w8)) (boot : List LogEntry) (bud : BudgetNames) (md : RNMode)
    (tab : GName) (dyn : Option ((e : GooseExts) → @DynCfg e))
    (HB : BootLog ps ctxs boot) :
    ⊢ allocClientGen (GF := GF) E cfg dyn (fun _ _ => True) (LogEntry.toEntries boot 0)
        (allocOut N boot bud md tab) (N .@ "raft") := by
  unfold allocClientGen
  iintro %γr %Hγr #Hc HrL Hfa Hrfa ⟨%γT, #HspT, #Hpis⟩
  obtain ⟨-, -, -, HbL, HNs⟩ := Hγr
  have Hblen : (boot.length : Int) < (receiptBound GF : Int) + γr.reBoot.length := by
    have := receiptBound_pos (GF := GF)
    rw [HbL, toEntries_length]; omega
  imod mono_list_own_alloc (GF := GF) boot with ⟨%γf, Hf, #Hflb⟩
  imod mono_list_own_alloc (GF := GF) boot with ⟨%γo, Ho, #Holb⟩
  imod ghost_map_alloc_empty (GF := GF) (K := List w8) (V := GName × List LogEntry) with ⟨%γc, Hca⟩
  icases ((monoListAuthOwn_fractional (GF := GF) γo
      boot).fractional (1 : Qp).half (1 : Qp).half).1
    $$ [Ho] with ⟨Ho1, Ho2⟩
  · rw [Qp.half_add_half]; iexact Ho
  let γ : Cluster := ⟨γr, γf, γo, γc, bud, γT, md.all, tab⟩
  imod inv_alloc (apiN N) E (apiInvBody (GF := GF) γ) $$ [HrL Hf Ho1 Hfa Hrfa] with #Hinv
  · inext
    unfold apiInvBody
    iexists LogEntry.toEntries boot 0, bootFresh (LogEntry.toEntries boot 0), ∅, ∅
    rw [strip_toEntries, (BootLog_opsOf HB)]
    iframe HrL Hf Ho1 Hfa Hrfa
    isplitr
    · ipureintro; refine ⟨BootLog_idx HB, ?_⟩; rw [toEntries_length]; exact Hblen
    isplitr
    · unfold freshOk
      imodintro
      iintro %k %Hk
      unfold bootFresh at Hk
      rcases bootFreshFrom_lookup ∅ _ k Hk with h | ⟨e, he, hek⟩
      · exact absurd h (by simp [GMap.lookup_empty])
      · obtain ⟨j, hj⟩ := List.getElem?_of_mem he
        subst hek
        iapply (BigSepL.bigSepL_lookup (Φ := fun _ (e : EntryM) =>
          propIsAt (GF := GF) γr (entKey e.Type' e.Data') γT) hj) $$ Hpis
    isplitr
    · iapply cmtFacts_bootOk γ (BootLog_ok HB)
    isplitr
    · unfold rdKeys
      imodintro
      iintro %c %Hc
      exact absurd Hc (by simp [GMap.lookup_empty])
    isplitr
    · unfold rdFreshOk
      imodintro
      iintro %c %Hc
      exact absurd Hc (by simp [GMap.lookup_empty])
    · unfold rdLent
      iapply BigSepM.bigSepM_empty.2
      all_goals iempintro
  ihave #Hinv' : apiInv (GF := GF) γ N $$ []
  · unfold apiInv; iexact Hinv
  ihave #Hnoop := api_noopAu γ N HNs $$ Hinv'
  imodintro
  iframe Hnoop
  unfold allocOut
  iexists γ
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  iframe Hinv' HspT
  ihave #Hblb : isCommittedLogLb (GF := GF) γ boot $$ []
  · unfold isCommittedLogLb
    rw [(BootLog_opsOf HB)]
    iright; iframe Hflb Holb
    isplitr; · ipureintro; exact Hblen
    unfold cmtFactsS
    iexists LogEntry.toEntries boot 0
    isplitr; · ipureintro; exact strip_toEntries boot 0
    iapply cmtFacts_bootOk γ (BootLog_ok HB)
  iframe Hblb
  isplitl [Ho2]
  · unfold ownCommittedOps
    iframe Ho2
    iexists boot
    rw [(BootLog_opsOf HB)]
    iframe Hblb
    ipureintro; rfl
  · unfold ownReadCtxs
    iexists ∅
    iframe Hca
    ipureintro
    intro c
    constructor <;> intro h <;> exact absurd h (by simp [Membership.mem, GMap.lookup_empty])

theorem listToSet_ne_empty (ps : List w64) (Hne : ps ≠ []) : GMap.listToSet ps ≠ ∅ := by
  intro h
  obtain ⟨p, ps', rfl⟩ := List.exists_cons_of_ne_nil Hne
  have : p ∈ GMap.listToSet (p :: ps') := (GMap.elem_of_list_to_set p _).2 (List.mem_cons_self ..)
  rw [h] at this
  exact (GMap.not_elem_of_empty p) this

end alloc

/-! ## What raft's commit facts and read states give the client -/

section facts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

theorem raftN_api (N : Namespace) {E : CoPset} (HE : ↑N ⊆ E) (x : String) :
    (↑((N .@ "raft") .@ x) : CoPset) ⊆ E \ ↑(apiN N) := by
  intro p hp
  have h1 : p ∈ (↑(N .@ "raft") : CoPset) := nclose_subseteq (N .@ "raft") x p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨HE p (nclose_subseteq N "raft" p h1),
    fun h => ndot_ne_disjoint N (show "raft" ≠ "api" by decide) p ⟨h1, h⟩⟩

/-- **A raft commit fact, as the client sees it**: a lower bound of the full log (and so of the
requested entries), whose entries are at their positions. -/
theorem api_committed_lb (γ : Cluster) (N : Namespace) (E : CoPset) (HE : ↑N ⊆ E)
    (D : List EntryM) :
    ⊢ clusterInv (GF := GF) γ N -∗ isCommitted γ.raft D ={E}=∗
      isCommittedLogLb γ (strip D) ∗ ⌜IdxOk D⌝ := by
  iintro #Hci #HD
  unfold clusterInv
  icases Hci with ⟨%HNs, #Hcinv, #Hinv, -⟩
  unfold apiInv apiInvBody
  have Ha := apiN_sub N HE
  iinv Hinv with ⟨%L, %F, %RF, %RL, >HrL, >%Hidx, >Hfull, >Hops, >HF, >#HFok, >#Hcf, >HRF, >#HRk, #HRFok, HRL⟩ Hclose
  ihave #Hli := raftCommitInv_log γ.raft $$ Hcinv
  have Hl : (↑(raftLogN γ.raft) : CoPset) ⊆ E \ ↑(apiN N) := by
    unfold raftLogN raftN; rw [HNs]; exact raftN_api N HE "log"
  unfold raftLogInv raftLogInvBody logRest
  iinv Hli with ⟨%P, >HP, >#Hj, >Htbl, >Hwt, >#Hds, >Hq1⟩ Hclose1
  iunfold rLog at HrL
  ihave %HLeq := ghostVar_agree γ.raft.reRLog P rlq L (1 : Qp).half $$ Hq1 HrL
  subst HLeq
  ihave %HDP := isCommitted_prefix γ.raft D P $$ HD HP
  imod Hclose1 $$ [HP Htbl Hwt Hq1] with -
  · inext
    iexists P
    iframe HP Hj Htbl Hwt Hds Hq1
  ihave #Hflb := monoListLbOwn_get γ.full 1 (strip P) $$ Hfull
  ihave #Holb := monoListLbOwn_get γ.ops (1 : Qp).half (opsOf (strip P)) $$ Hops
  imod Hclose $$ [HrL Hfull Hops HF HRF HRL] with -
  · inext
    iexists P, F, RF, RL
    unfold rLog
    iframe HrL Hfull Hops HF HFok Hcf HRF HRk HRFok HRL
    ipureintro; exact Hidx
  imodintro
  isplitl []
  · unfold isCommittedLogLb
    iright
    isplitl []
    · iapply monoListLbOwn_le _ (strip_prefix HDP) $$ Hflb
    isplitl []
    · iapply monoListLbOwn_le _ (opsOf_prefix (strip_prefix HDP)) $$ Holb
    isplitl []
    · ipureintro
      have := HDP.length_le; have := Hidx.2; rw [strip_length]; omega
    iapply cmtFactsS_prefix γ P (strip D) (strip_prefix HDP) $$ Hcf
  ipureintro
  intro k e Hk
  obtain ⟨r, rfl⟩ := HDP
  exact Hidx.1 k e (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp Hk).1]; exact Hk)

/-- (2026-11-24, the leader-completeness law: `notes/etcd-dist-d6.md`, T4 round 4, (C)) **A committed
lower bound's certificate**: `l` is empty, or a prefix of the global committed log `P` (at its
indices, `IdxOk`), which is the bootstrap log or is justified by a commit quorum `cq γ t n G`
(`P = G.take n`) of the leader `ldr` of `t` (`committedJust`). -/
theorem api_committed_cert (γ : Cluster) (N : Namespace) (E : CoPset) (HE : ↑N ⊆ E)
    (l : List LogEntry) :
    ⊢ clusterInv (GF := GF) γ N -∗ isCommittedLogLb γ l ={E}=∗
      ⌜l = []⌝ ∨ ∃ P, ⌜l <+: strip P ∧ IdxOk P⌝ ∗ isCommitted γ.raft P ∗
        (⌜P = γ.raft.reBoot ∧ PlogWf base0 γ.raft.reBoot ∧ ∀ e ∈ γ.raft.reBoot, e.Term' = W64 1⌝ ∨
          ∃ t n G ldr, cq γ.raft t n G ∗ ⌜P = G.take (uint.Z n).toNat⌝ ∗ isLeader γ.raft ldr t) := by
  iintro #Hci Hlb
  unfold isCommittedLogLb
  icases Hlb with (%Hl | ⟨#Hflb, -⟩)
  · imodintro; ileft; ipureintro; exact Hl
  unfold clusterInv
  icases Hci with ⟨%HNs, #Hcinv, #Hinv, -⟩
  unfold apiInv apiInvBody
  have Ha := apiN_sub N HE
  iinv Hinv with ⟨%L, %F, %RF, %RL, >HrL, >%Hidx, >Hfull, >Hops, >HF, >#HFok, >#Hcf, >HRF, >#HRk, #HRFok, HRL⟩ Hclose
  ihave #Hli := raftCommitInv_log γ.raft $$ Hcinv
  have Hl : (↑(raftLogN γ.raft) : CoPset) ⊆ E \ ↑(apiN N) := by
    unfold raftLogN raftN; rw [HNs]; exact raftN_api N HE "log"
  unfold raftLogInv raftLogInvBody logRest
  iinv Hli with ⟨%P, >HP, >#Hj, >Htbl, >Hwt, >#Hds, >Hq1⟩ Hclose1
  iunfold rLog at HrL
  ihave %HLeq := ghostVar_agree γ.raft.reRLog P rlq L (1 : Qp).half $$ Hq1 HrL
  subst HLeq
  ihave #HPc := ownCommitted_lb γ.raft P $$ HP
  icases mono_list_auth_lb_valid $$ Hfull Hflb with %Hpre
  imod Hclose1 $$ [HP Htbl Hwt Hq1] with -
  · inext
    iexists P
    iframe HP Hj Htbl Hwt Hds Hq1
  imod Hclose $$ [HrL Hfull Hops HF HRF HRL] with -
  · inext
    iexists P, F, RF, RL
    unfold rLog
    iframe HrL Hfull Hops HF HFok Hcf HRF HRk HRFok HRL
    ipureintro; exact Hidx
  imodintro
  iright
  iexists P
  isplitr; · ipureintro; exact ⟨Hpre.2, Hidx.1⟩
  iframe HPc
  iunfold committedJust at Hj
  icases Hj with (%Hb | ⟨%t, %n, %G, %ldr, #Hcq, %HG, #Hld, -⟩)
  · ileft; ipureintro; exact Hb
  · iright; iexists t, n, G, ldr; iframe Hcq Hld; ipureintro; exact HG

/-- A log whose term at `c` is known is at least `c` long. -/
theorem termAt_len (F : List EntryM) (c : w64) (h : plogTermAt base0 F c ≠ none) :
    uint.nat c ≤ F.length := by
  have := (not_congr (plogTermAt_none_range base0 F c)).1 h
  unfold plogLastIndexZ at this
  rw [base0_index] at this
  have := rUnat_eq c
  omega

theorem termAt_some_of_le (F : List EntryM) (c : w64) (hc : uint.nat c ≤ F.length) :
    plogTermAt base0 F c ≠ none := by
  intro h
  rcases (plogTermAt_none_range base0 F c).1 h with h | h
  · rw [base0_index] at h; have := word.unsigned_range c; omega
  · unfold plogLastIndexZ at h; rw [base0_index] at h; have := rUnat_eq c; omega

/-- **A commit witness names a committed log as long as its index.** Its full log has a term at
the index (`commitJ`: the bootstrap log's, or a commit fact's, `cqAt`), so is that long. -/
theorem commitWit_len (γr : RaftNames) (t c : w64) :
    ⊢ commitWit (GF := GF) γr t c -∗ ∃ L, isCommitted γr L ∗ ⌜L.length = uint.nat c⌝ := by
  iintro #Hw
  iunfold commitWit at Hw
  icases Hw with ⟨%F, -, -, #Hin, #Hc⟩
  ihave #Hj := commitIn_j γr F c t $$ Hin
  iunfold commitJ at Hj
  have Hcn : (uint.Z c).toNat = uint.nat c := by have := rUnat_eq c; omega
  ihave %HF : ⌜uint.nat c ≤ F.length⌝ $$ []
  · icases Hj with (%Hb | ⟨%t', %n, %G, #Hq⟩)
    · ipureintro
      by_cases h0 : uint.nat c = 0
      · omega
      apply termAt_len
      rw [← Hb.2]
      apply termAt_some_of_le
      have := Hb.1; have := rUnat_eq c; omega
    · icases Hq with ⟨#Hq, %Hcn2⟩
      icases cq_cqAt γr t' n G $$ Hq with ⟨%a, %cf, %q, Hq'⟩
      iunfold cqAt at Hq'
      icases Hq' with ⟨%Hn, -⟩
      ipureintro
      have HnG := (plogTermAt_some_range _ _ _ _ Hn).2
      unfold plogLastIndexZ at HnG; rw [base0_index] at HnG
      apply termAt_len
      rw [← Hcn2.2.2]
      apply termAt_some_of_le
      have := Hcn2.1; have := rUnat_eq c; have := rUnat_eq n; omega
  iexists F.take (uint.Z c).toNat
  iframe Hc
  ipureintro
  rw [List.length_take, Hcn]; omega

/-- (2026-10-27) **The log through index `c` was committed at term `t`** (the draft's
`committedAtTerm`): raft's commit witness, and a committed log as long as its index, as the client
knows it; (keepfix (c), 2026-11-28) and the term budget covers `t` (`termLB`): `t` is a term some node
reached. -/
def committedAtTerm (γ : Cluster) (_N : Namespace) (t c : w64) : IProp GF :=
  iprop(commitWit γ.raft t c ∗ termLB γ.bud t ∗
    ∃ l, isCommittedLogLb γ l ∗ ⌜l.length = uint.nat c⌝)

instance committedAtTerm_persistent (γ : Cluster) (N : Namespace) (t c : w64) :
    Persistent (committedAtTerm (GF := GF) γ N t c) := by
  unfold committedAtTerm; infer_instance

/-- (keepfix (c) step 2's (b1), 2026-12-10) timeless: the witness, the budget's bound and the committed log. -/
instance committedAtTerm_timeless (γ : Cluster) (N : Namespace) (t c : w64) :
    Timeless (committedAtTerm (GF := GF) γ N t c) := by
  unfold committedAtTerm termLB; infer_instance

theorem committedAtTerm_of_raft (γ : Cluster) (N : Namespace) (E : CoPset) (HE : ↑N ⊆ E)
    (t c : w64) :
    ⊢ clusterInv (GF := GF) γ N -∗ commitWit γ.raft t c -∗ termLB γ.bud t ={E}=∗
      committedAtTerm γ N t c := by
  iintro #Hci #Hw #Htlb
  icases commitWit_len γ.raft t c $$ Hw with ⟨%L, #HL, %Hlen⟩
  imod api_committed_lb γ N E HE L $$ Hci HL with ⟨#Hlb, -⟩
  imodintro
  unfold committedAtTerm
  iframe Hw Htlb
  iexists strip L
  iframe Hlb
  ipureintro; rw [strip_length]; exact Hlen

/-- (2026-10-27) What a hard state says, the committed log delivered with it of length `n` (raft's
`hsWit`, as the client sees it). (2026-10-28, stage U3d, until 2026-10-31: or nothing outside raft's
no-snapshot mode, the witness of a snapshot `Ready` bounding the log before the snapshot; it now
bounds the one delivered up to it, the snapshot's index being at most the commit index.) (keepfix (c),
F1, 2026-11-27: the bound out of the disjunction, so a zero record bounds the delivered log by 0;
F2': a nonzero commit index comes with a nonzero term once the bootstrap log is non-empty, `TermPos`.) -/
def hsCommitted (γ : Cluster) (N : Namespace) (h : HardStateM) (n : Nat) : IProp GF :=
  iprop(⌜(n : Int) ≤ uint.Z h.Commit'⌝ ∗ ⌜TermPos γ.raft h⌝ ∗
    (⌜h = hsZero⌝ ∨ committedAtTerm γ N h.Term' h.Commit'))

instance hsCommitted_persistent (γ : Cluster) (N : Namespace) (h : HardStateM) (n : Nat) :
    Persistent (hsCommitted (GF := GF) γ N h n) := by
  unfold hsCommitted; infer_instance

theorem hsCommitted_of_raft (γ : Cluster) (N : Namespace) (E : CoPset) (HE : ↑N ⊆ E)
    (h : HardStateM) (n : Nat) :
    ⊢ clusterInv (GF := GF) γ N -∗ hsWit γ.raft h n -∗ termLB γ.bud h.Term' ={E}=∗
      hsCommitted γ N h n := by
  iintro #Hci #Hw #Htlb
  iunfold hsWit at Hw
  unfold hsCommitted
  icases Hw with ⟨%Hn, %Hp, (%H | #Hw)⟩
  · imodintro; isplitr; · ipureintro; exact Hn
    isplitr; · ipureintro; exact Hp
    ileft; ipureintro; exact H
  imod committedAtTerm_of_raft γ N E HE _ _ $$ Hci Hw Htlb with #Hc
  imodintro
  isplitr; · ipureintro; exact Hn
  isplitr; · ipureintro; exact Hp
  iright
  iexact Hc

/-- (keepfix (c), F1) `hsCommitted` with its bound inside the disjunction, as a received `Ready`
states it (`readyGot`). -/
theorem hsCommitted_disj (γ : Cluster) (N : Namespace) (h : HardStateM) (n : Nat) :
    hsCommitted (GF := GF) γ N h n ⊢
      ⌜h = hsZero ∧ (n : Int) ≤ uint.Z h.Commit'⌝ ∨ committedAtTerm γ N h.Term' h.Commit' ∗
        ⌜(n : Int) ≤ uint.Z h.Commit' ∧
          (0 < γ.raft.reBoot.length → 1 ≤ uint.Z h.Commit' → h.Term' ≠ W64 0)⌝ := by
  unfold hsCommitted
  iintro ⟨%Hn, %Hp, (%H | #H)⟩
  · ileft; ipureintro; exact ⟨H, Hn⟩
  · iright; iframe H; ipureintro
    refine ⟨Hn, fun hb h1 h0 => ?_⟩
    have := Hp (List.length_pos_iff.mp hb) h1
    rw [h0] at this; revert this; word

/-- **A read state** (persistent): raft's (`readOk`), its context committed (`γ.ctxs`) after a log
no longer than its index. -/
def readStateOk (γ : Cluster) (N : Namespace) (c : List w8) (idx : w64) : IProp GF :=
  iprop(clusterInv γ N ∗ readOk γ.raft c idx ∗ ∃ (γq : GName) (l0 : List LogEntry),
    c ↪[γ.ctxs]□ ((γq, l0) : GName × List LogEntry) ∗ ⌜l0.length ≤ uint.nat idx⌝)

instance readStateOk_persistent (γ : Cluster) (N : Namespace) (c : List w8) (idx : w64) :
    Persistent (readStateOk (GF := GF) γ N c idx) := by
  unfold readStateOk; infer_instance

/-- A context with a raft read was deposited by the adapter or lent (`rdLent`): its fresh token is in
raft's registry, so the adapter minted it; its key. -/
theorem api_readReq_dep (γ : Cluster) (N : Namespace) (E : CoPset) (HE : ↑N ⊆ E)
    (c : List w8) (Lc : List EntryM) :
    ⊢ clusterInv (GF := GF) γ N -∗ readReq γ.raft c Lc ={E}=∗ readKey γ c := by
  iintro #Hci #Hrq
  unfold clusterInv
  icases Hci with ⟨%HNs, #Hcinv, #Hinv, -⟩
  ihave #Hrq0 := Hrq
  unfold readReq
  icases Hrq with ⟨%γq, #Hel, -⟩
  unfold apiInv apiInvBody
  have Ha := apiN_sub N HE
  iinv Hinv with ⟨%L, %F, %RF, %RL, >HrL, >%Hidx, >Hfull, >Hops, >HF, >#HFok, >#Hcf, >HRF, >#HRk, #HRFok, HRL⟩ Hclose
  ihave #Hri := raftCommitInv_reg γ.raft $$ Hcinv
  have Hr : (↑(raftRegN γ.raft) : CoPset) ⊆ E \ ↑(apiN N) := by
    unfold raftRegN raftN; rw [HNs]; exact raftN_api N HE "reg"
  unfold raftRegInv regsOwn
  iinv Hri with ⟨%l, >Hq2, Hregs⟩ Hclose2
  iunfold regsAt at Hregs
  icases Hregs with ⟨%R, %RR, Hprops, Hreads, #Hnoop⟩
  iunfold readsReg at Hreads
  icases Hreads with ⟨>Hra, Hs⟩
  icases ghost_map_lookup $$ Hra Hel with %HRc
  ihave Hs := (BigSepM.bigSepM_later).1 $$ Hs
  icases (BigSepM.bigSepM_lookup_acc (Φ := fun c r =>
      iprop(▷ (readSlot (GF := GF) γ.raft r l ∗ rdFresh γ.raft c))) HRc).1 $$ Hs
    with ⟨⟨Hsl, >Hfr⟩, Hsback⟩
  iunfold rdFresh at Hfr
  icases ghost_map_lookup $$ HRF Hfr with %HRFc
  ihave Hs := Hsback $$ [Hsl Hfr]
  · inext; iframe Hsl; unfold rdFresh; iexact Hfr
  imod Hclose2 $$ [Hq2 Hprops Hra Hs] with -
  · iexists l
    iframe Hq2
    unfold regsAt readsReg
    inext
    iexists R, RR
    iframe Hprops Hnoop Hra
    iexact Hs
  imod Hclose $$ [HrL Hfull Hops HF HRF HRL] with -
  · inext
    iexists L, F, RF, RL
    iframe HrL Hfull Hops HF HFok Hcf HRF HRk HRFok HRL
    ipureintro; exact Hidx
  imodintro
  iunfold rdKeys at HRk
  icases HRk $$ %c %HRFc with (#Hk | ⟨-, %γ2, #Hel2⟩)
  · iexact Hk
  · unfold readKey readReq
    iexists γ2, [], Lc
    iframe Hel2 Hrq0
    ipureintro; simp

/-- A context with a raft read of which the client has an `isReadCtx`: deposited by the adapter (a
lent context has none, `rdLent_ctx_absurd`), its deposit's predicate the context's. -/
theorem api_readReq_ctx (γ : Cluster) (N : Namespace) (E : CoPset) (HE : ↑N ⊆ E)
    (c : List w8) (Lc : List EntryM) (Q : List LogEntry → IProp GF) :
    ⊢ clusterInv (GF := GF) γ N -∗ readReq γ.raft c Lc -∗ isReadCtx γ N c Q ={E}=∗
      ▷ readDep γ c := by
  iintro #Hci #Hrq #Hctx
  unfold clusterInv
  icases Hci with ⟨%HNs, #Hcinv, #Hinv, -⟩
  ihave #Hrq0 := Hrq
  unfold readReq
  icases Hrq with ⟨%γq, #Hel, -⟩
  unfold apiInv apiInvBody
  have Ha := apiN_sub N HE
  iinv Hinv with ⟨%L, %F, %RF, %RL, >HrL, >%Hidx, >Hfull, >Hops, >HF, >#HFok, >#Hcf, >HRF, >#HRk, #HRFok, HRL⟩ Hclose
  ihave #Hri := raftCommitInv_reg γ.raft $$ Hcinv
  have Hr : (↑(raftRegN γ.raft) : CoPset) ⊆ E \ ↑(apiN N) := by
    unfold raftRegN raftN; rw [HNs]; exact raftN_api N HE "reg"
  unfold raftRegInv regsOwn
  iinv Hri with ⟨%l, >Hq2, Hregs⟩ Hclose2
  iunfold regsAt at Hregs
  icases Hregs with ⟨%R, %RR, Hprops, Hreads, #Hnoop⟩
  iunfold readsReg at Hreads
  icases Hreads with ⟨>Hra, Hs⟩
  icases ghost_map_lookup $$ Hra Hel with %HRc
  ihave Hs := (BigSepM.bigSepM_later).1 $$ Hs
  icases (BigSepM.bigSepM_lookup_acc (Φ := fun c r =>
      iprop(▷ (readSlot (GF := GF) γ.raft r l ∗ rdFresh γ.raft c))) HRc).1 $$ Hs
    with ⟨⟨Hsl, >Hfr⟩, Hsback⟩
  iunfold rdFresh at Hfr
  icases ghost_map_lookup $$ HRF Hfr with %HRFc
  ihave Hs := Hsback $$ [Hsl Hfr]
  · inext; iframe Hsl; unfold rdFresh; iexact Hfr
  imod Hclose2 $$ [Hq2 Hprops Hra Hs] with -
  · iexists l
    iframe Hq2
    unfold regsAt readsReg
    inext
    iexists R, RR
    iframe Hprops Hnoop Hra
    iexact Hs
  ihave #Hd : ▷ (readDep γ c ∨ ⌜(RL !! c).isSome⌝) $$ []
  · inext
    iunfold rdFreshOk at HRFok
    iapply HRFok $$ %c %HRFc
  icases Hd with (#Hd | >%Hl)
  · imod Hclose $$ [HrL Hfull Hops HF HRF HRL] with -
    · inext
      iexists L, F, RF, RL
      iframe HrL Hfull Hops HF HFok Hcf HRF HRk HRFok HRL
      ipureintro; exact Hidx
    imodintro
    iexact Hd
  · iunfold isReadCtx at Hctx
    icases Hctx with ⟨%γq1, %l1, #Hel1, #Hsp1, -⟩
    icases rdLent_ctx_absurd γ RL c γq1 l1 Q Hl $$ HRL Hel1 Hsp1 with >%Hf
    exact Hf.elim

/-- **A raft read state, as the client sees it.** -/
theorem api_readState (γ : Cluster) (N : Namespace) (E : CoPset) (HE : ↑N ⊆ E)
    (st : ReadStateM) :
    ⊢ clusterInv (GF := GF) γ N -∗ EtcdGrove.readStateRaw γ.raft st ={E}=∗
      readStateOk γ N st.RequestCtx' st.Index' := by
  iintro #Hci #Hst
  iunfold EtcdGrove.readStateRaw at Hst
  icases Hst with ⟨%c, %Hc, #Hok⟩
  rw [Hc]
  ihave #Hok' := Hok
  iunfold readOk at Hok'
  icases Hok' with ⟨%Lc, #Hrq, %HLcb⟩
  imod api_readReq_dep γ N E HE c Lc $$ Hci Hrq with #Hdep
  iunfold readKey at Hdep
  icases Hdep with ⟨%γq, %l0, %Lc', #Hel, #Hrq', %Hl0⟩
  iunfold readReq at Hrq Hrq'
  icases Hrq with ⟨%γr, #Hr, -⟩
  icases Hrq' with ⟨%γr', #Hr', -⟩
  ihave %Hag := ghostMapElem_agree $$ Hr Hr'
  have HLc : Lc' = Lc := by simp only [Prod.mk.injEq] at Hag; exact Hag.2.symm
  subst HLc
  imodintro
  unfold readStateOk
  iframe Hci Hok
  iexists γq, l0
  iframe Hel
  ipureintro
  have := uint_nat_eq st.Index'
  omega

theorem api_readStates (γ : Cluster) (N : Namespace) (E : CoPset) (HE : ↑N ⊆ E)
    (sts : List ReadStateM) :
    ⊢ clusterInv (GF := GF) γ N -∗ ([∗list] st ∈ sts, EtcdGrove.readStateRaw γ.raft st) ={E}=∗
      [∗list] st ∈ sts, readStateOk γ N st.RequestCtx' st.Index' := by
  induction sts with
  | nil =>
    iintro #_ -
    imodintro
    iapply (BigSepL.bigSepL_nil (Φ := fun _ (st : ReadStateM) =>
      readStateOk (GF := GF) γ N st.RequestCtx' st.Index')).2
    iempintro
  | cons st sts ih =>
    iintro #Hci H
    icases (BigSepL.bigSepL_cons (Φ := fun _ (st : ReadStateM) =>
      EtcdGrove.readStateRaw (GF := GF) γ.raft st)).1 $$ H with ⟨H1, H⟩
    imod api_readState γ N E HE st $$ Hci H1 with #H1
    imod ih $$ Hci H with H
    imodintro
    iapply (BigSepL.bigSepL_cons (Φ := fun _ (st : ReadStateM) =>
      readStateOk (GF := GF) γ N st.RequestCtx' st.Index')).2
    iframe H1 H

theorem readStateOk_used_impl (γ : Cluster) (N : Namespace) (c : List w8) (idx : w64)
    (U : GSet (List w8)) :
    readStateOk (GF := GF) γ N c idx ∗ ownReadCtxs γ U ⊢ ⌜c ∈ U⌝ := by
  unfold readStateOk ownReadCtxs
  iintro ⟨⟨-, -, %γq, %l0, #Hel, -⟩, %M, HM, %HU⟩
  icases ghost_map_lookup $$ HM Hel with %HMc
  ipureintro
  apply (HU c).mpr
  show (M.lookup c).isSome = true
  show (M !! c).isSome = true
  rw [HMc]; rfl

/-- A client's lower bound is a raft commit fact. -/
theorem api_lb_committed (γ : Cluster) (N : Namespace) (E : CoPset) (HE : ↑N ⊆ E)
    (l : List LogEntry) :
    ⊢ clusterInv (GF := GF) γ N -∗ isCommittedLogLb γ l ={E}=∗
      ∃ D : List EntryM, ⌜strip D = l⌝ ∗ isCommitted γ.raft D := by
  iintro #Hci #Hl
  unfold clusterInv
  icases Hci with ⟨%HNs, #Hcinv, #Hinv, -⟩
  unfold apiInv apiInvBody
  have Ha := apiN_sub N HE
  iinv Hinv with ⟨%L, %F, %RF, %RL, >HrL, >%Hidx, >Hfull, >Hops, >HF, >#HFok, >#Hcf, >HRF, >#HRk, #HRFok, HRL⟩ Hclose
  have Hl : (↑(raftLogN γ.raft) : CoPset) ⊆ E \ ↑(apiN N) := by
    unfold raftLogN raftN; rw [HNs]; exact raftN_api N HE "log"
  imod rLog_committed γ.raft L (E \ ↑(apiN N)) Hl $$ Hcinv HrL with ⟨HrL, #HLc⟩
  iunfold isCommittedLogLb at Hl
  icases Hl with (%Hnil | ⟨#Hfl, -⟩)
  · imod Hclose $$ [HrL Hfull Hops HF HRF HRL] with -
    · inext
      iexists L, F, RF, RL
      iframe HrL Hfull Hops HF HFok Hcf HRF HRk HRFok HRL
      ipureintro; exact Hidx
    imodintro
    iexists []
    isplitr
    · ipureintro; rw [Hnil]; rfl
    · iapply isCommitted_mono γ.raft _ _ List.nil_prefix $$ HLc
  icases mono_list_auth_lb_valid $$ Hfull Hfl with %Hpre
  imod Hclose $$ [HrL Hfull Hops HF HRF HRL] with -
  · inext
    iexists L, F, RF, RL
    iframe HrL Hfull Hops HF HFok Hcf HRF HRk HRFok HRL
    ipureintro; exact Hidx
  imodintro
  iexists L.take l.length
  isplitr
  · ipureintro
    obtain ⟨r, hr⟩ := Hpre.2
    unfold strip
    rw [List.map_take]
    show List.take l.length (strip L) = l
    rw [← hr]; exact List.take_left
  · iapply isCommitted_mono γ.raft _ _ (List.take_prefix _ _) $$ HLc

/-- Collecting a read's result at a committed log `L` at least as long as the deposit's: the
result predicate the read was deposited with (named `γq`) holds of `L`, under the invariant's
later. (`read_collect` without the comparison with a predicate of the client's.) -/
theorem read_collect_raw (γr : RaftNames) (E : CoPset) (c : List w8) (γq : GName)
    (Lc L : List EntryM) :
    ↑(raftN γr) ⊆ E → Lc.length ≤ L.length →
    ⊢ raftCommitInv (GF := GF) γr -∗ c ↪[γr.reReads]□ ((γq, Lc) : GName × List EntryM) -∗
      isCommitted γr L ={E}=∗
      ▷ ∃ Qr : List EntryM → IProp GF, savedPredOwn γq DFrac.discard Qr ∗ □ Qr L := by
  intro HE Hlen
  iintro #Hinv #Hel #HL
  ihave #Hri := raftCommitInv_reg γr $$ Hinv
  ihave #Hli := raftCommitInv_log γr $$ Hinv
  have HE1 := raftRegN_of HE
  unfold raftRegInv regsOwn
  iinv Hri with ⟨%l, >Hq2, Hregs⟩ Hclose2
  have HE2 := raftLogN_of_diff HE
  unfold raftLogInv raftLogInvBody logRest
  iinv Hli with ⟨%P, >HP, >#Hj, >Htbl, >Hwt, >#Hds, >Hq1⟩ Hclose1
  ihave %Heq := ghostVar_agree γr.reRLog P rlq l rlq $$ Hq1 Hq2
  subst Heq
  ihave %HLP := isCommitted_prefix γr L P $$ HL HP
  iunfold regsAt at Hregs
  icases Hregs with ⟨%R, %RR, Hprops, Hreads, #Hnoop⟩
  iunfold readsReg at Hreads
  icases Hreads with ⟨>Hra, Hs⟩
  icases ghost_map_lookup $$ Hra Hel with %HRc
  ihave Hs := (BigSepM.bigSepM_later).1 $$ Hs
  ihave #Hslot : ▷ readSlot γr (γq, Lc) P $$ [Hs]
  · ihave ⟨⟨#Hsl, -⟩, -⟩ := (BigSepM.bigSepM_delete (Φ := fun c r =>
      iprop(▷ (readSlot (GF := GF) γr r P ∗ rdFresh γr c))) HRc).1 $$ Hs
    iexact Hsl
  imod Hclose1 $$ [HP Htbl Hwt Hq1] with -
  · inext
    iexists P
    iframe HP Hj Htbl Hwt Hds Hq1
  imod Hclose2 $$ [Hq2 Hprops Hra Hs] with -
  · iexists P
    iframe Hq2
    unfold regsAt readsReg
    inext
    iexists R, RR
    iframe Hprops Hnoop Hra
    iexact Hs
  imodintro
  inext
  iunfold readSlot at Hslot
  icases Hslot with ⟨%Qr', #Hsp', #-, %Hpre, #Hres⟩
  have HlenP : L.length ≤ P.length := HLP.length_le
  have Hn : Lc.length ≤ L.length ∧ L.length ≤ P.length := ⟨Hlen, HlenP⟩
  ihave #HQ' := Hres $$ %L.length %Hn
  have HtL : P.take L.length = L := by
    obtain ⟨r, rfl⟩ := HLP; exact List.take_left
  rw [HtL]
  iexists Qr'
  iframe Hsp' HQ'

/-- **What a read state tells the client** of a context it committed: the read took effect when
the committed log was `l`, of length `idx`, and gave `Q` of its requested entries. (Changed from
the draft: a ghost update within `N`, given a committed log at least `idx` long, the result
under two laters; see the report.) -/
theorem readStateOk_ctx_impl (γ : Cluster) (N : Namespace) (c : List w8) (idx : w64)
    (Q : List LogEntry → IProp GF) (l' : List LogEntry) (E : CoPset) (HE : ↑N ⊆ E) :
    uint.nat idx ≤ l'.length →
    ⊢ readStateOk γ N c idx -∗ isReadCtx γ N c Q -∗ isCommittedLogLb γ l' ={E}=∗
      ∃ l, ⌜l.length = uint.nat idx⌝ ∗ isCommittedLogLb γ l ∗ ▷ ▷ □ Q (opsOf l) := by
  intro Hle
  iintro #Hst #Hctx #Hl'
  unfold readStateOk
  icases Hst with ⟨#Hci, #Hok, %γq0, %l00, #Hel0, -⟩
  ihave #Hci' := Hci
  iunfold clusterInv at Hci'
  icases Hci' with ⟨%HNs, #Hcinv, -⟩
  iunfold readOk at Hok
  icases Hok with ⟨%Lc, #Hrq, %HLc⟩
  imod api_readReq_ctx γ N E HE c Lc Q $$ Hci Hrq Hctx with #Hdep
  imod api_lb_committed γ N E HE l' $$ Hci Hl' with ⟨%D, %HD, #HDc⟩
  have HDlen : D.length = l'.length := by rw [← HD, strip_length]
  have Hn : uint.nat idx ≤ D.length := by rw [HDlen]; exact Hle
  ihave #HL := isCommitted_mono γ.raft (D.take (uint.nat idx)) D (List.take_prefix _ _) $$ HDc
  have HLlen : (D.take (uint.nat idx)).length = uint.nat idx := by
    rw [List.length_take]; omega
  unfold readReq
  icases Hrq with ⟨%γr, #Hrel, -⟩
  have HrN : ↑(raftN γ.raft) ⊆ E := by unfold raftN; rw [HNs]; exact raftN_sub N HE
  have HLc' : Lc.length ≤ (D.take (uint.nat idx)).length := by
    rw [HLlen]; have := uint_nat_eq idx; omega
  imod read_collect_raw γ.raft E c γr Lc (D.take (uint.nat idx)) HrN HLc' $$ Hcinv Hrel HL
    with HX
  have Hsl : strip (D.take (uint.nat idx)) = l'.take (uint.nat idx) := by
    unfold strip; rw [List.map_take]; show List.take _ (strip D) = _; rw [HD]
  imodintro
  iexists l'.take (uint.nat idx)
  isplitr
  · ipureintro; rw [List.length_take]; omega
  isplitr
  · iapply isCommittedLogLb_mono_impl γ _ _ (List.take_prefix _ _) $$ Hl'
  inext
  icases HX with ⟨%Qr, #Hsp, #HQr⟩
  iunfold readDep at Hdep
  icases Hdep with ⟨%γq, %l0, %Q0, #Hel, #HspQ, #Hrd⟩
  iunfold isRead at Hrd
  icases Hrd with ⟨%γr', %Lc', #Hrel', #Hspr⟩
  ihave %Hagr := ghostMapElem_agree $$ Hrel Hrel'
  cases Hagr
  unfold isReadCtx
  icases Hctx with ⟨%γq1, %l1, #Hel1, #Hsp1, -⟩
  ihave %Hag1 := ghostMapElem_agree $$ Hel Hel1
  cases Hag1
  ihave #Heq1 := saved_pred_agree γr DFrac.discard DFrac.discard Qr (qrOf Q0)
    (D.take (uint.nat idx)) $$ Hsp Hspr
  ihave #Heq2 := saved_pred_agree γq DFrac.discard DFrac.discard Q0 Q
    (opsOf (l'.take (uint.nat idx))) $$ HspQ Hsp1
  inext
  ihave Hiff1 := internalEq_iff _ _ $$ Heq1
  icases Hiff1 with ⟨Hiff1, -⟩
  ihave Hiff2 := internalEq_iff _ _ $$ Heq2
  icases Hiff2 with ⟨Hiff2, -⟩
  imodintro
  iapply Hiff2
  ihave HQ0 := Hiff1 $$ HQr
  unfold qrOf
  rw [Hsl]
  iexact HQ0

end facts

/-! ## Snapshots' certificates

A snapshot's certificate as the client sees it (`snapshotCert`): raft's configuration certificate
and its data's, the latter over a committed log the client knows (`isCommittedLogLb`), so that its
laws need no invariant. Raft's (`raftSnapCertD`) and the client's convert into each other within
`N` (`snapshotCert_of_raft`, `raft_of_snapshotCert`). The storage's registry is tied to the
client's certificates (`storageCertLink`), hence to raft's (`storCertOk`) at the cluster's
certificate namespace `N` (`RaftNames.reCertNs`: the conversion opens the adapter's invariant, inside
`N`). A `MemoryStorage`'s registry invariant (`storageCertInv`) is at `N .@ "cert"`. -/

section cert
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- (2026-10-28, stage U2) What raft's `snapAtOk` says of the committed prefix `L` of the
snapshot `k`'s length, in a cluster that keeps a registry of the snapshots made: its last term is
`k`'s, `k`'s lists are well formed and from the end of bootstrap denote the mode's configuration of `L` -- (2026-10-28, the
decision switch) its fold over the decisions `M`. -/
def SnapAtPure (γr : RaftNames) (k : SnapTrip) (L : List EntryM) (M : DecMap) : Prop :=
  γr.reSnapReg ≠ none → L.getLast?.map EntryM.Term' = some k.sid.term' ∧ SnapListsOk k ∧
    ∀ D, γr.dyn = some D → ∃ c, D.fold M L = some c ∧ (γr.reBoot.length ≤ L.length → c = k.cfgM)

/-- **The snapshot `k` is certified** for the cluster: raft's configuration certificate, and its
data what the cluster admits of a committed log as long as its index, which the client knows.
(2026-10-27; auth-lease S4, 2026-11-16: in every mode, since a member of a cluster in raft's
no-snapshot mode makes snapshots, only never installs one: `readySnap`'s mode fact.)
(2026-10-28, stage U2) In a cluster that keeps a registry of the snapshots made
(`RaftNames.reSnapReg`), what raft's `snapAtOk` says, of the client's committed log, and the
registry's record of the snapshot (`snapRegOk`). -/
def snapshotCert (γ : Cluster) (_N : Namespace) (k : SnapTrip) : IProp GF :=
  iprop(raftSnapCert γ.raft k ∗ ∃ (L : List EntryM) (M : DecMap),
    isCommittedLogLb γ (strip L) ∗ decLb γ.raft M ∗
    ⌜IdxOk L ∧ L.length = uint.nat k.sid.index' ∧ γ.raft.reSnapOk L k.dat ∧ SnapAtPure γ.raft k L M⌝ ∗
    snapRegOk γ.raft k.sid.index' k.dat)

instance snapshotCert_persistent (γ : Cluster) (N : Namespace) (k : SnapTrip) :
    Persistent (snapshotCert (GF := GF) γ N k) := by
  unfold snapshotCert; infer_instance

instance snapshotCert_timeless (γ : Cluster) (N : Namespace) (k : SnapTrip) :
    Timeless (snapshotCert (GF := GF) γ N k) := by
  unfold snapshotCert; infer_instance

theorem IdxOk_base {L : List EntryM} (H : IdxOk L) :
    ∀ (k : Nat) (e : EntryM), L[k]? = some e → uint.Z e.Index' = ((0 + k + 1 : Nat) : Int) := by
  intro k e Hk; rw [H k e Hk]; push_cast; omega

theorem snapshotCert_of_raft (γ : Cluster) (N : Namespace) (E : CoPset) (HE : ↑N ⊆ E)
    (k : SnapTrip) :
    ⊢ clusterInv (GF := GF) γ N -∗ raftSnapCertD γ.raft k ={E}=∗ snapshotCert γ N k := by
  iintro #Hci #Hk
  iunfold raftSnapCertD at Hk
  icases Hk with ⟨#Hc, #Hd⟩
  iunfold snapDataOk at Hd
  icases Hd with ⟨%L, #HL, %HLp, #Hreg⟩
  ihave #Hat : snapAtOk γ.raft k $$ []
  · iunfold raftSnapCert at Hc; icases Hc with ⟨-, -, -, #H⟩; iexact H
  ihave ⟨%M, #HM, %Hap⟩ : iprop(∃ M : DecMap, decLb γ.raft M ∗ ⌜SnapAtPure γ.raft k L M⌝) $$ []
  · iunfold snapAtOk at Hat
    icases Hat with (%Hn | ⟨%L', %M', #HL', #HM', %HL'p⟩)
    · iexists ∅
      isplitr; · iapply decLb_empty
      ipureintro; intro h; exact absurd Hn h
    · icases isCommitted_agree γ.raft L L' $$ HL HL' with %Hpre
      have HLL : L = L' := by
        rcases Hpre with h | h
        · exact h.eq_of_length (by rw [HLp.1, HL'p.1])
        · exact (h.eq_of_length (by rw [HLp.1, HL'p.1])).symm
      subst HLL
      iexists M'
      iframe HM'
      ipureintro; intro _; exact HL'p.2
  imod api_committed_lb γ N E HE L $$ Hci HL with ⟨#Hlb, %Hidx⟩
  imodintro
  unfold snapshotCert
  iframe Hc
  iexists L, M
  iframe Hlb Hreg HM
  ipureintro; exact ⟨Hidx, HLp.1, HLp.2, Hap⟩

theorem raft_of_snapshotCert (γ : Cluster) (N : Namespace) (E : CoPset) (HE : ↑N ⊆ E)
    (k : SnapTrip) :
    ⊢ clusterInv (GF := GF) γ N -∗ snapshotCert γ N k ={E}=∗ raftSnapCertD γ.raft k := by
  iintro #Hci #Hk
  iunfold snapshotCert at Hk
  icases Hk with ⟨#Hc, %L, %M, #Hlb, -, %HL, #Hreg⟩
  imod api_lb_committed γ N E HE (strip L) $$ Hci Hlb with ⟨%D, %HD, #HDc⟩
  imod api_committed_lb γ N E HE D $$ Hci HDc with ⟨-, %HDi⟩
  have HDL : D = L := by
    rw [← toEntries_strip D 0 (IdxOk_base HDi), ← toEntries_strip L 0 (IdxOk_base HL.1), HD]
  subst HDL
  imodintro
  unfold raftSnapCertD snapDataOk
  iframe Hc
  iexists D
  iframe HDc Hreg
  ipureintro; exact ⟨HL.2.1, HL.2.2.1⟩

-- (U8 v2, 2026-10-29) `storageCertLink`, `storCertOk_of_link`, `certElemApi`, `storageCertInv` and
-- their laws (the old contract's certificate registry) removed: raft's certificate link is over its
-- storage names' pins (`storCertOk γ sn`), made at `RestartNode`.

theorem toEntries_idx (l : List LogEntry) (Hl : l.length < 2 ^ 64) :
    IdxOk (LogEntry.toEntries l 0) := by
  intro k e Hk
  rw [toEntries_getElem?] at Hk
  cases hb : l[k]? with
  | none => rw [hb] at Hk; cases Hk
  | some e0 =>
    rw [hb] at Hk
    simp only [Option.map_some, Option.some.injEq] at Hk
    subst Hk
    have hk : k < l.length := (List.getElem?_eq_some_iff.mp hb).1
    show uint.Z (W64 ((0 + k + 1 : Nat) : Int)) = _
    have : ((0 + k + 1 : Nat) : Int) < 2 ^ 64 := by omega
    rw [uint_Z_W64 _ (by omega) this]
    push_cast; omega

end cert

/-! ## The nodes -/

/-! ## A channel receive's update, with a fancy update after it

(`recvAu_wand` with an update at `⊤` in the wand: every commit of a receive ends at `⊤`.) -/

section recvFupd
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
variable (γc : ChanNames) (V : Type) [Pos.Countable V] [ZeroVal V]


end recvFupd

section recvFupdHeap1588
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
variable (γc : ChanNames) (V : Type) [Pos.Countable V] [ZeroVal V]

theorem recvNestedAu_wand_fupd (Φ1 Φ2 : V → Bool → IProp GF) :
    ⊢ recvNestedAu γc V Φ1 -∗ (∀ v ok, Φ1 v ok ={⊤}=∗ Φ2 v ok) -∗ recvNestedAu γc V Φ2 := by
  unfold recvNestedAu
  iintro Hau Hw Hnc
  imod Hau $$ Hnc with ⟨Hnc, Hau⟩
  imodintro
  iframe Hnc
  inext
  icases Hau with ⟨%s, Hoc, Hcont⟩
  iexists s
  iframe Hoc
  rcases s with _ | _ | _ | _ | _ | _ | (_ | ⟨_, _⟩)
  all_goals first
    | (iintro H; imod Hcont $$ H with H; iapply Hw $$ H)
    | iexact Hcont
    | itrivial




end recvFupdHeap1588

section recvFupd
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
variable (γc : ChanNames) (V : Type) [Pos.Countable V] [ZeroVal V]
end recvFupd

section recvFupdHeap1607
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
variable (γc : ChanNames) (V : Type) [Pos.Countable V] [ZeroVal V]

theorem recvAu_wand_fupd (Φ1 Φ2 : V → Bool → IProp GF) :
    ⊢ recvAu γc V Φ1 -∗ (∀ v ok, Φ1 v ok ={⊤}=∗ Φ2 v ok) -∗ recvAu γc V Φ2 := by
  unfold recvAu
  iintro Hau Hw Hnc
  imod Hau $$ Hnc with ⟨Hnc, Hau⟩
  imodintro
  iframe Hnc
  inext
  icases Hau with ⟨%s, Hoc, Hcont⟩
  iexists s
  iframe Hoc
  rcases s with (_ | ⟨_, _⟩) | _ | _ | _ | _ | _ | (_ | ⟨_, _⟩)
  case Idle =>
    iintro H
    imod Hcont $$ H with H
    imodintro
    iapply recvNestedAu_wand_fupd $$ H Hw
  all_goals first
    | (iintro H; imod Hcont $$ H with H; iapply Hw $$ H)
    | iexact Hcont
    | itrivial



end recvFupdHeap1607

section recvFupd
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
variable (γc : ChanNames) (V : Type) [Pos.Countable V] [ZeroVal V]
end recvFupd

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- What a node's names say of it: of the cluster's names and budget, in the cluster's mode (`Cluster.mode`). (2026-10-27: until then in the static mode, taking
snapshots; raft-final, 2026-10-29, U9: until then also taking snapshots from the network unless the
cluster is in raft's no-snapshot mode, `NodeNames.snapIn`, deleted.) -/
def NodeOk (γ : Cluster) (γn : NodeNames) : Prop :=
  γn.raft = γ.raft ∧ γn.bud = γ.bud ∧ γn.mode = γ.mode inferInstance

/-- The configuration names of a node's `NodeNames` (`Cluster.nodeTab`); (2026-10-29, stage U9a) and its
`live` name, by which `nodeLive` and `nodeStopped` agree. -/
abbrev CfgNames := GName × GName × GName × GName × GName × Nat × Nat × Nat × Nat × Nat × Nat × GName ×
  (GName × GName × GName × GName × GName) × GName × GName × List GName

/-- (U8 v2, 2026-10-29) with the node's storage names (`NodeNames.sn`), by which the API's
`nodeAppliedLb`/`snapGiven` (of the node's id) are the floor's and the snapshot hand-out's lower
bounds of the node's log (`nodeStorNames`). -/
def cfgNamesOf (γn : NodeNames) : CfgNames :=
  (γn.dlm, γn.cap, γn.ccq, γn.cam, γn.live, γn.sn.ga, γn.sn.gg, γn.sn.gsv, γn.sn.gd, γn.sn.gk,
    -- (2026-11-01, durability stage II(g), approved fix A) the generation of the id's slot, so that
    -- a `nodeRunning` share is at the driver's generation (`api_enter`)
    γn.gen,
    -- (2026-11-05, the lease-expiry plan's E2 revision 5) the start tag's name, so that
    -- `nodeStartTag` is of the node object
    γn.start,
    -- (2026-11-12, trace-check implementation step 1) the token escrow's names, so that a driver's
    -- claim (`readyToksClaim`) names the escrow of the node it advances
    γn.esc.tup, γn.sn.history, γn.sn.installs,
    -- (2026-11-21, the crash invariant) the names of the arm the node was started from, so that
    -- a `nodeRunning` share is a view of the driver's arm
    γn.cx.toList)

/-- **Node `n`'s configuration names are `γn`'s** (persistent).
(2026-11-22, kvraft decision B) The handle's own names: the node table, which held the entry, is
gone (`NodeH`). -/
def nodeTabOk (_γ : Cluster) (n : NodeH) (γn : NodeNames) : IProp GF :=
  iprop(⌜γn = n.names⌝)

instance nodeTabOk_persistent (γ : Cluster) (n : NodeH) (γn : NodeNames) :
    Persistent (nodeTabOk (GF := GF) γ n γn) := by
  unfold nodeTabOk; infer_instance

theorem nodeTabOk_agree (γ : Cluster) (n : NodeH) (γ1 γ2 : NodeNames) :
    ⊢ nodeTabOk (GF := GF) γ n γ1 -∗ nodeTabOk γ n γ2 -∗ ⌜(cfgNamesOf γ1) = (cfgNamesOf γ2)⌝ := by
  unfold nodeTabOk
  iintro %E1 %E2
  ipureintro; rw [E1, E2]

/-- (2026-11-01, durability stage I-4; until then `nodeStorNames γ id sn`, through the id's table
entry) **The storage of key `K` is named by raft's storage names `sn`** (persistent): set once, at
the attach (`restartStorage`'s continuation, where raft allocates `K`). By this the API's
`nodeAppliedLb γ K`/`nodeCommitLb γ K` are the floor's, the snapshot hand-out's and the certified
terms' lower bounds of the one node attached to it. -/
def storKeyNames (K : GName) (sn : StorNames) : IProp GF :=
  dghostVar K DFrac.discard (sn.ga, sn.gg, sn.gsv, sn.gd, sn.gk, sn.a0, sn.c0, sn.ct, sn.sz, sn.history, sn.installs, sn.t0)

instance storKeyNames_persistent (K : GName) (sn : StorNames) :
    Persistent (storKeyNames (GF := GF) K sn) := by
  unfold storKeyNames; infer_instance

instance storKeyNames_timeless (K : GName) (sn : StorNames) :
    Timeless (storKeyNames (GF := GF) K sn) := by
  unfold storKeyNames; infer_instance

theorem storKeyNames_agree (K : GName) (sn1 sn2 : StorNames) :
    ⊢ storKeyNames (GF := GF) K sn1 -∗ storKeyNames K sn2 -∗ ⌜sn1 = sn2⌝ := by
  unfold storKeyNames
  iintro #E1 #E2
  ihave %H := dghostVar_agree _ _ _ _ _ $$ E1 E2
  ipureintro
  simp only [Prod.mk.injEq] at H
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := H
  cases sn1; cases sn2; simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12; rfl

/-- (U8 v2, 2026-10-29; 2026-11-01, durability stage I-4: keyed by the storage's key, with
`snapGiven` merged in) **Compacting the storage of key `K` up to `k` is safe** (the API's
`nodeAppliedLb`): `k = 0`, or a lower bound of the floor its node's log published (`storFloor`), or
of a snapshot it handed out (which `Advance` applies: `appliedSnap`), or (2026-11-01, durability
stage I-6) at most the applied bound the attach recorded (`StorNames.a0`, raft's `raftBnd`). -/
def nodeAppliedLbU (γ : Cluster) (K : GName) (k : Nat) : IProp GF :=
  iprop(⌜k = 0⌝ ∨ ∃ sn : StorNames, storKeyNames K sn ∗
    (monoNatLbOwn sn.ga k ∨ monoNatLbOwn sn.gg k ∨ ⌜k ≤ sn.a0⌝))


end node

section nodeHeap1719
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (2026-11-01, durability stage I-4; until then the open `storDL γ id i`) **The node on the
storage of key `K` has committed at least `i`** (the API's `nodeCommitLb`): a committed log `l` at
least `i` long whose every term raft certified for the storage, or which is below a snapshot it
handed out (`raftDL` of each of its entries; at the attach, the stored commit's prefix: the keys
from the base up, the snapshot hand-out's lower bound at the base below it). -/
def nodeCommitLbU (γ : Cluster) (K : GName) (i : Nat) : IProp GF :=
  iprop(⌜i = 0⌝ ∨ ∃ (sn : StorNames) (l : List LogEntry), storKeyNames K sn ∗
    isCommittedLogLb γ l ∗ ⌜i ≤ l.length⌝ ∗
    [∗list] j ↦ e ∈ LogEntry.toEntries l 0, raftDL sn (j + 1) e.Term')



end nodeHeap1719

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
instance nodeAppliedLbU_persistent (γ : Cluster) (K : GName) (k : Nat) :
    Persistent (nodeAppliedLbU (GF := GF) γ K k) := by
  unfold nodeAppliedLbU; infer_instance

instance nodeAppliedLbU_timeless (γ : Cluster) (K : GName) (k : Nat) :
    Timeless (nodeAppliedLbU (GF := GF) γ K k) := by
  unfold nodeAppliedLbU; infer_instance


end node

section nodeHeap1791
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

instance nodeCommitLbU_persistent (γ : Cluster) (K : GName) (i : Nat) :
    Persistent (nodeCommitLbU (GF := GF) γ K i) := by
  unfold nodeCommitLbU; infer_instance




end nodeHeap1791

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap1797
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

instance nodeCommitLbU_timeless (γ : Cluster) (K : GName) (i : Nat) :
    Timeless (nodeCommitLbU (GF := GF) γ K i) := by
  unfold nodeCommitLbU raftDL; infer_instance



end nodeHeap1797

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
theorem nodeAppliedLbU_zero (γ : Cluster) (K : GName) : ⊢ nodeAppliedLbU (GF := GF) γ K 0 := by
  unfold nodeAppliedLbU; iintro; ileft; ipureintro; rfl

theorem nodeAppliedLbU_mono (γ : Cluster) (K : GName) (k k' : Nat) (h : k' ≤ k) :
    nodeAppliedLbU (GF := GF) γ K k ⊢ nodeAppliedLbU γ K k' := by
  unfold nodeAppliedLbU
  iintro (%H | ⟨%sn, #Hs, (#Hl | #Hl | %Hl)⟩)
  · ileft; ipureintro; omega
  · iright; iexists sn; iframe Hs; ileft; iapply monoNatLbOwn_le k' h $$ Hl
  · iright; iexists sn; iframe Hs; iright; ileft; iapply monoNatLbOwn_le k' h $$ Hl
  · iright; iexists sn; iframe Hs; iright; iright; ipureintro; omega


end node

section nodeHeap1815
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem nodeCommitLbU_zero (γ : Cluster) (K : GName) : ⊢ nodeCommitLbU (GF := GF) γ K 0 := by
  unfold nodeCommitLbU; iintro; ileft; ipureintro; rfl




end nodeHeap1815

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap1820
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem nodeCommitLbU_mono (γ : Cluster) (K : GName) (i i' : Nat) (h : i' ≤ i) :
    nodeCommitLbU (GF := GF) γ K i ⊢ nodeCommitLbU γ K i' := by
  unfold nodeCommitLbU
  iintro (%H | ⟨%sn, %l, #Hs, #Hc, %Hl, #Hd⟩)
  · ileft; ipureintro; omega
  · iright; iexists sn, l; iframe Hs Hc Hd; ipureintro; omega




end nodeHeap1820

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
/-- (2026-11-01, durability stage I-2; candidate 12 §1) **Node `id`'s durable state is `S`** (the
API's `raftState`): the protocol's durable half at `S` (`ownDurGhost`: its share of the promise
authorities at the entered maps, `S`'s durable invariants), and the term budget's lower bound at
`S`'s term (amendment 3: what the restarted node's `run` needs, `runPre`'s `termLB`); (2026-11-02,
stage II (p)) and the budget's invariant, which a restarted node's channels need (`isNodeChan`;
`StartNode` has it from `nodeBoot`). -/
def raftStateU (γ : Cluster) (id : w64) (S : RaftState) : IProp GF :=
  iprop(ownDurGhost γ.raft id S ∗ termLB γ.bud S.term ∗ inv budgetN (budgetInv γ.bud))


/-- (2026-11-01, durability stage I-2; candidate 12 §1) **No node of `id` runs** (the API's
`nodeVacant`): the id's protocol slot (`raftIdSlot`: the other half of its virtual maps, its
generation whole with a free queue, the leader-side authorities), which a node's `run` hands back
at its stop (the `stop` handshake's answer). (Until then the id's part was `joinSlotU`'s and
`nodeBootU`'s: the protocol ghost at the initial state and the id's node table, pinned for good by
its first start.) -/
def nodeVacantU (γ : Cluster) (id : w64) : IProp GF :=
  raftIdSlot γ.raft id

variable [CrashGS GF] in
/-- (2026-11-21, the crash invariant: `notes/raft-crash-law-design.md` (i)) **No node of `id` runs,
armed for a crash** (the API's `nodeVacantA`): the id's slot split by `raft_arm` into the node's
views of arm `x` of its crash invariant (`raftArmed`). -/
def nodeVacantAU (γ : Cluster) (id : w64) (x : CrashNames) : IProp GF :=
  raftArmed γ.raft id x

variable [CrashGS GF] in
/-- (2026-11-21) **Arm `x` of `id`'s crash invariant** (the API's `nodeCrashTok`): the token that
gives the slot back after a crash (`raftCrashTok`, `raft_crash`). -/
def nodeCrashTokU (γ : Cluster) (id : w64) (x : CrashNames) : IProp GF :=
  raftCrashTok γ.raft id x

/-- (2026-11-21) **The node at `n` was started from arm `x`** (the API's `nodeArm`, persistent): its
node table's entry records the arm's names (`cfgNamesOf`). -/
def nodeArmU (n : NodeH) (γ : Cluster) (x : CrashNames) : IProp GF :=
  iprop(∃ γn, nodeTabOk γ n γn ∗ ⌜γn.cx = x⌝)

instance nodeArmU_persistent (n : NodeH) (γ : Cluster) (x : CrashNames) :
    Persistent (nodeArmU (GF := GF) n γ x) := by
  unfold nodeArmU; infer_instance

theorem nodeArmU_agree (n : NodeH) (γ : Cluster) (x x' : CrashNames) :
    ⊢ nodeArmU (GF := GF) n γ x -∗ nodeArmU n γ x' -∗ ⌜x = x'⌝ := by
  unfold nodeArmU
  iintro ⟨%γ1, #T1, %H1⟩ ⟨%γ2, #T2, %H2⟩
  ihave %Hcn := nodeTabOk_agree γ n γ1 γ2 $$ T1 T2
  ipureintro
  simp only [cfgNamesOf, Prod.mk.injEq] at Hcn
  rw [← H1, ← H2]
  exact CrashNames.toList_inj Hcn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

variable [CrashGS GF] in
theorem nodeVacant_arm_impl (γ : Cluster) (id : w64) (E : CoPset) :
    ⊢ nodeVacantU (GF := GF) γ id ={E}=∗ ∃ x, nodeVacantAU γ id x ∗ nodeCrashTokU γ id x := by
  unfold nodeVacantU nodeVacantAU nodeCrashTokU
  exact raft_arm E γ.raft id

variable [CrashGS GF] in
theorem nodeCrash_impl (γ : Cluster) (N : Namespace) (id : w64) (x : CrashNames) (E : CoPset)
    (HE : ↑N ⊆ E) (HNs : γ.raft.reNs = N .@ "raft") :
    ⊢ crashed -∗ nodeCrashTokU (GF := GF) γ id x ={E}=∗ nodeVacantU γ id := by
  unfold nodeCrashTokU nodeVacantU
  have HrE : (↑(raftN γ.raft) : CoPset) ⊆ E := by
    intro p hp
    unfold raftN at hp; rw [HNs] at hp
    exact HE p (nclose_subseteq N "raft" p hp)
  exact raft_crash E γ.raft id x HrE

variable [CrashGS GF] in
theorem nodeVacantA_crashTok_agree_impl (γ : Cluster) (N : Namespace) (id : w64) (x x' : CrashNames)
    (E : CoPset) (HE : ↑N ⊆ E) (HNs : γ.raft.reNs = N .@ "raft") :
    ⊢ notCrashed -∗ nodeVacantAU (GF := GF) γ id x -∗ nodeCrashTokU γ id x' ={E}=∗
      notCrashed ∗ nodeVacantAU γ id x ∗ nodeCrashTokU γ id x' ∗ ⌜x = x'⌝ := by
  unfold nodeVacantAU nodeCrashTokU
  have HC : (↑(crashNs γ.raft id) : CoPset) ⊆ E := by
    intro p hp
    have hp' := crashNs_raftN γ.raft id p hp
    unfold raftN at hp'; rw [HNs] at hp'
    exact HE p (nclose_subseteq N "raft" p hp')
  exact raftArmed_crashTok_agree E γ.raft id x x' HC


end node

section nodeHeap1846
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- The driver's view of the configuration depends on the configuration names only. -/
theorem nodeCfg_names (γ1 γ2 : NodeNames) (H : (cfgNamesOf γ1) = (cfgNamesOf γ2)) (ca : Nat)
    (cfg : CCState) : nodeCfg (GF := GF) γ1 ca cfg ⊢ nodeCfg γ2 ca cfg := by
  simp only [cfgNamesOf, Prod.mk.injEq] at H
  obtain ⟨-, h2, h3, h4, -⟩ := H
  unfold nodeCfg; rw [h2, h3, h4]




end nodeHeap1846

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap1855
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem dlvLb_names (γ1 γ2 : NodeNames) (H : (cfgNamesOf γ1) = (cfgNamesOf γ2)) (ds : List EntryM) :
    dlvLb (GF := GF) γ1 ds ⊢ dlvLb γ2 ds := by
  simp only [cfgNamesOf, Prod.mk.injEq] at H
  unfold dlvLb dlvKeys dlvKeysAt; rw [H.1, H.2.2.2.2.2.2.2.2.1]




end nodeHeap1855

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap1862
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- Raft's nodes at one location have one id (`isNode`'s persistent points-to's). -/
theorem isNode_id_agree (γ1 γ2 : NodeNames) (id1 id2 : w64) (n : Loc) :
    ⊢ EtcdGrove.isNodeChan (GF := GF) γ1 id1 n -∗ EtcdGrove.isNodeChan γ2 id2 n -∗ ⌜id1 = id2⌝ := by
  iintro H1 H2
  iunfold EtcdGrove.isNodeChan at H1 H2
  icases H1 with ⟨%nv1, %r1, %lok1, H1⟩
  icases H2 with ⟨%nv2, %r2, %lok2, H2⟩
  icases H1 with ⟨#Hn1, #Hr1, #Hi1, -⟩
  icases H2 with ⟨#Hn2, #Hr2, #Hi2, -⟩
  icombine Hn1 Hn2 gives %Hnv
  subst Hnv
  icombine Hr1 Hr2 gives %Hr
  subst Hr
  icombine Hi1 Hi2 gives %Hi
  ipureintro; exact Hi




end nodeHeap1862

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap1880
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **A running node** `n` of id `id` in the cluster `γ` (persistent): raft's node, of the
cluster's names and budget (`NodeOk`), the names its table names (`nodeTabOk`: so that `nodeStopped`,
`nodeRunning` and the storage's names agree on them), and the cluster's invariants with the read
credits' exchange (`rdPool`) and the cluster's names (`UniNames`). (raft-final, 2026-10-29, U7/K5/U8:
the design's §2.8; until then without the table's entry, the exchange and the names.) -/
def isNode (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) : IProp GF :=
  iprop(∃ γn : NodeNames, ⌜NodeOk γ γn⌝ ∗ EtcdGrove.isNodeChan γn id n.loc ∗ nodeTabOk γ n γn ∗
    clusterInv γ N ∗ rdPool γ N ∗
    -- (raft-final, 2026-10-29, F1 of the statements' review) the cluster's names, for the
    -- `sentMsg` the node's `Ready`s hand out
    ⌜UniNames γ N⌝)




end nodeHeap1880

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2010
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

instance isNode_persistent (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) :
    Persistent (isNode (GF := GF) n γ N id) := by
  unfold isNode; infer_instance




end nodeHeap2010

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap1900
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (2026-10-29, stage U9a) **The node runs**, a share `q` of the client's token (`q = 1`: the
whole, which `node.Stop` takes): raft's node `n` with the client's half of `live` (`nodeLiveRaw`).
Only a node of a dynamic cluster, whose table (`nodeTabOk`) names its `live` name, so that this and
`nodeStopped` agree on the node's names (`nodeRunning_stopped_impl`, `nodeRunning_split_impl`):
nothing else makes two `isNodeChan`s of one location name the same ghost state. -/
def nodeRunning (n : NodeH) (γ : Cluster) (_N : Namespace) (q : Qp) : IProp GF :=
  iprop(∃ (γn : NodeNames) (id : w64), ⌜NodeOk γ γn ∧ γn.mode.isDyn = true⌝ ∗
    EtcdGrove.isNodeChan γn id n.loc ∗ nodeTabOk γ n γn ∗ EtcdGrove.nodeLiveRaw γn q)




end nodeHeap1900

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap1911
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (2026-10-29, stage U9a) **The node stopped** (persistent): `run` closed `done`
(`nodeStoppedRaw`). For a dynamic cluster's node, of the names its table names (`nodeTabOk`), so that
it excludes the node's running (`nodeRunning_stopped_impl`). (raft-final, 2026-10-29, U9: until then
also, for a static cluster's node, of some names of the node.) -/
def nodeStopped (n : NodeH) (γ : Cluster) (_N : Namespace) : IProp GF :=
  iprop(∃ (γn : NodeNames) (id : w64), ⌜NodeOk γ γn⌝ ∗ EtcdGrove.isNodeChan γn id n.loc ∗
    nodeTabOk γ n γn ∗ EtcdGrove.nodeStoppedRaw γn)




end nodeHeap1911

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2069
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

instance nodeStopped_persistent (n : NodeH) (γ : Cluster) (N : Namespace) :
    Persistent (nodeStopped (GF := GF) n γ N) := by
  unfold nodeStopped; infer_instance



end nodeHeap2069

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
/-- Two dynamic nodes' names at one location, of one cluster's table, have one `live` name.
(2026-11-01, durability stage I-2: the table keyed by the location, so no id agreement needed.) -/
theorem nodeNames_live_agree (γ : Cluster) (γ1 γ2 : NodeNames) (n : NodeH) :
    ⊢ nodeTabOk (GF := GF) γ n γ1 -∗ nodeTabOk γ n γ2 -∗ ⌜γ1.live = γ2.live⌝ := by
  iintro #T1 #T2
  ihave %Hn := nodeTabOk_agree γ n γ1 γ2 $$ T1 T2
  simp only [cfgNamesOf, Prod.mk.injEq] at Hn
  ipureintro; exact Hn.2.2.2.2.1


end node

section nodeHeap2084
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem nodeRunning_stopped_impl (n : NodeH) (γ : Cluster) (N : Namespace) (q : Qp) :
    nodeRunning (GF := GF) n γ N q ∗ nodeStopped n γ N ⊢ False := by
  unfold nodeRunning nodeStopped
  iintro ⟨⟨%γ1, %id1, %Hok1, #H1, #T1, Hl⟩, ⟨%γ2, %id2, %Hok2, #H2, #T2, #Hs⟩⟩
  ihave %Hlv := nodeNames_live_agree γ γ1 γ2 n $$ T1 T2
  unfold EtcdGrove.nodeLiveRaw EtcdGrove.nodeStoppedRaw
  rw [Hlv]
  icases Hl with ⟨Hl, -⟩
  ihave %H := dghostVar_agree _ _ _ _ _ $$ Hl Hs
  cases H




end nodeHeap2084

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2097
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem nodeRunning_split_impl (n : NodeH) (γ : Cluster) (N : Namespace) (p q : Qp) :
    nodeRunning (GF := GF) n γ N (p + q) ⊣⊢ nodeRunning n γ N p ∗ nodeRunning n γ N q := by
  unfold nodeRunning
  constructor
  · iintro ⟨%γ1, %id1, %Hok1, #H1, #T1, Hl⟩
    icases (EtcdGrove.nodeLiveRaw_fractional (GF := GF) γ1).fractional p q |>.1 $$ Hl with ⟨Hl1, Hl2⟩
    isplitl [Hl1]
    · iexists γ1, id1; iframe Hl1 H1 T1; ipureintro; exact Hok1
    · iexists γ1, id1; iframe Hl2 H1 T1; ipureintro; exact Hok1
  · iintro ⟨⟨%γ1, %id1, %Hok1, #H1, #T1, Hl1⟩, ⟨%γ2, %id2, %Hok2, #H2, #T2, Hl2⟩⟩
    ihave %Hlv := nodeNames_live_agree γ γ1 γ2 n $$ T1 T2
    ihave %Hid := isNode_id_agree γ1 γ2 id1 id2 n.loc $$ H1 H2
    subst Hid
    ihave %Hg1 := EtcdGrove.isNode_id γ1 id1 n.loc $$ H1
    ihave %Hg2 := EtcdGrove.isNode_id γ2 id1 n.loc $$ H2
    have Hr : γ2.raft = γ1.raft := Hok2.1.1.trans Hok1.1.1.symm
    have Hi : γ2.id = γ1.id := Hg2.trans Hg1.symm
    iexists γ1, id1
    iframe H1 T1
    isplitr
    · ipureintro; exact Hok1
    iunfold EtcdGrove.nodeLiveRaw at Hl1 Hl2
    icases Hl1 with ⟨Hl1, Hs1⟩
    icases Hl2 with ⟨Hl2, Hs2⟩
    -- (2026-11-21) the arms agree through the node table (`cfgNamesOf` records them)
    ihave %Hcn := nodeTabOk_agree γ n γ1 γ2 $$ T1 T2
    have Hcx : γ2.cx = γ1.cx := by
      simp only [cfgNamesOf, Prod.mk.injEq] at Hcn
      exact (CrashNames.toList_inj Hcn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).symm
    ihave Hs2 : genView γ1.raft γ1.id γ1.cx q.half γ2.gen $$ [Hs2]
    · rw [← Hr, ← Hi, ← Hcx]; iexact Hs2
    iunfold genView at Hs1 Hs2
    icases Hs1 with ⟨#Hi1, Hs1⟩
    icases Hs2 with ⟨-, Hs2⟩
    ihave %Hgen := ghostVar_agree _ _ _ _ _ $$ Hs1 Hs2
    iapply ((EtcdGrove.nodeLiveRaw_fractional (GF := GF) γ1).fractional p q).2
    unfold EtcdGrove.nodeLiveRaw genView
    isplitl [Hl1 Hs1]
    · iframe Hl1 Hi1 Hs1
    isplitl [Hl2]
    · rw [Hlv]; iexact Hl2
    iframe Hi1
    rw [Hgen]
    iexact Hs2




end nodeHeap2097

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap1996
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- The node's `Ready` channel `ch` (persistent): the node struct's `readyc`. -/
def isReadyChan (n : NodeH) (_γ : Cluster) (_N : Namespace) (ch : Loc) : IProp GF :=
  iprop(∃ nv : node, n.loc ↦□ nv ∗ ⌜ch = nv.readyc'⌝)




end nodeHeap1996

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2166
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

instance isReadyChan_persistent (n : NodeH) (γ : Cluster) (N : Namespace) (ch : Loc) :
    Persistent (isReadyChan (GF := GF) n γ N ch) := by
  unfold isReadyChan; infer_instance




end nodeHeap2166

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2008
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **The `Ready` loop's token**: raft's driver token (idle, or busy with a `Ready`) at the raft
log `ds` the client sees as `st.delivered`, which is committed. A static node's also holds the
storage's certificate link and raft's view of the configuration (`nodeCfg`), which never moves; a
dynamic node's (2026-10-27) its configuration names (`nodeTabOk`: its view of the configuration is
`nodeConfig`, which the application holds apart), the witness of its hard state
(`hsCommitted`) and (2026-10-28, stage U3d) outside raft's no-snapshot mode the storage's certificate
link. (2026-10-31) The witness also after a snapshot `Ready`, bounding the log up to the snapshot.
(2026-11-01, durability stage I-8) The storage's key names raft's storage names
(`storKeyNames`); the durable state and role the driver's half of `dur` records (busy: both halves,
the one `run` gets back at `Advance`, `advanceP`); busy, the batch's maps `W` (`bw`'s half, the one
`run` gets back) with their fragments, which *enter* minted (`raft_enter`) and `run`'s `Advance`
needs for the batch's self-addressed messages (review 1's R7). -/
def nodeDriver (n : NodeH) (γ : Cluster) (N : Namespace) (st : NodeDriverState) : IProp GF :=
  iprop(∃ (γn : NodeNames) (id : w64) (ds : List EntryM),
    ⌜NodeOk γ γn ∧ γn.stor = st.storage ∧ strip ds = st.delivered⌝ ∗ clusterInv γ N ∗
    isCommittedLogLb γ st.delivered ∗
    -- (raft-final, 2026-10-29, U9: one cluster; until then the static node's `nodeCfg` or the
    -- dynamic node's table entry and hard state's witness)
    ⌜γn.mode.isDyn = true⌝ ∗ nodeTabOk γ n γn ∗ hsCommitted γ N st.hardState st.delivered.length ∗
    -- (2026-11-01, durability stage I-8) the storage's key, the durable state and the role
    storKeyNames st.key γn.sn ∗
    ((⌜st.handling = none⌝ ∗ EtcdGrove.nodeDriverChan γn id n.loc ds st.hardState ∗
       dghostVar γn.dur (DFrac.own (1 : Qp).half) (st.durable, st.role)) ∨
     (∃ (es : List EntryM) (L : Option SnapLoan) (W : DurMaps), ⌜st.handling = some (es, L)⌝ ∗
       nodeDriverBusy γn id n.loc ds es st.hardState L ∗
       dghostVar γn.dur (DFrac.own 1) (st.durable, st.role) ∗
       dghostVar γn.bw (DFrac.own (1 : Qp).half) (W, (st.durable, st.role)) ∗ durFrags γ.raft id W ∗
       -- (2026-11-01, stage II(g), approved fix D) the generation's queue, freed by *enter*
       slotFree γ.raft id γn.gen ∗
       -- (U8 v2, 2026-10-29) after a snapshot `Ready`, the snapshot handed out (what `Advance`'s
       -- post, `nodeAppliedLb`, is then)
       (match L with
        | none => iprop(True)
        | some l => storGiven γn.sn (uint.nat l.snap.Metadata'.Index')))))



end nodeHeap2008

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
/-- (2026-11-05, the lease-expiry plan's E2 revision 5; the tag after the review of 2026-11-05, N1)
**How the node `n` was started** (persistent): `n`'s entry of the cluster's table names its start
tag (`NodeNames.start`), which holds `boot`, discarded: `true` if `StartNode` made it (a new cluster's
bootstrap), `false` if `RestartNode` did. Each start allocates a fresh tag and writes it once; the
table pins the name per node object (`cfgNamesOf`), so a node has one tag. A write-once record of the
start, not a fact about the loop's later states. -/
def nodeStartTag (n : NodeH) (γ : Cluster) (boot : Bool) : IProp GF :=
  iprop(∃ γn : NodeNames, nodeTabOk γ n γn ∗ dghostVar γn.start DFrac.discard boot)

instance nodeStartTag_persistent (n : NodeH) (γ : Cluster) (boot : Bool) :
    Persistent (nodeStartTag (GF := GF) n γ boot) := by
  unfold nodeStartTag; infer_instance

/-- A sent message's snapshot, if it is a `MsgSnap`, is certified (`snapshotCert`). -/
def sentSnapCert (γ : Cluster) (N : Namespace) (st : MsgSt) : IProp GF :=
  iprop(⌜st.msg.Type' ≠ MsgSnap⌝ ∨
    ∃ sv, ⌜st.snap = some sv⌝ ∗ snapshotCert γ N (snapTrip sv sv.Metadata'.ConfState'.lists))

instance sentSnapCert_persistent (γ : Cluster) (N : Namespace) (st : MsgSt) :
    Persistent (sentSnapCert (GF := GF) γ N st) := by
  unfold sentSnapCert; infer_instance


/-- (open) **A message node `src`'s `Ready` handed out**: sent by that node of the cluster, of a
term within the cluster's budget; (2026-10-27) a `MsgSnap`'s snapshot certified for the client
(`sentMsg_snapshot`). -/
def sentMsg (γ : Cluster) (N : Namespace) (src : w64) (st : MsgSt) : IProp GF :=
  iprop(clusterInv γ N ∗ isRaftMsg γ.raft src st ∗ termLB γ.bud st.msg.Term' ∗
    sentSnapCert γ N st ∗
    -- (raft-final, 2026-10-29, U7) the read credits' exchange, for the receiver's `stepIn`
    rdPool γ N ∗
    -- (raft-final, 2026-10-29, F1 of the statements' review) the cluster's names: a snapshot's
    -- certificate then bounds its index (`snapAtOk`'s `SnapListsOk`, the registry being on)
    ⌜UniNames γ N⌝ ∗ replyEntered γ.raft st ∗
    -- (W02 `hBF`, stage 4, 2026-12-13) a `MsgSnap`'s destination a peer (`wirePeer`, the `Ready`'s)
    wirePeer γ.raft st)



instance sentMsg_persistent (γ : Cluster) (N : Namespace) (src : w64) (st : MsgSt) :
    Persistent (sentMsg (GF := GF) γ N src st) := by
  unfold sentMsg; infer_instance



/-- I-R. Either kind of network replication response proves positive-term
entry by the actual From member, even after a delayed delivery. -/
theorem sentMsg_replyEntered (γ : Cluster) (N : Namespace) (src : w64) (st : MsgSt)
    (hb : γ.raft.reBoot ≠ [])
    (hr : st.msg.Type' = MsgAppResp ∨ st.msg.Type' = MsgHeartbeatResp) :
    sentMsg (GF := GF) γ N src st ⊢ enteredPositive γ.raft st.msg.From' := by
  unfold sentMsg replyEntered
  iintro ⟨-, -, -, -, -, -, #H, -⟩
  iapply H $$ %(And.intro hb hr)

/-- A sent `MsgSnap` carries a certified snapshot (the draft's `sentMsg_snapshot`). -/
theorem sentMsg_snapshot_impl (γ : Cluster) (N : Namespace) (src : w64) (st : MsgSt) :
    st.msg.Type' = MsgSnap →
    sentMsg (GF := GF) γ N src st ⊢
      ∃ sv, ⌜st.snap = some sv⌝ ∗ snapshotCert γ N (snapTrip sv sv.Metadata'.ConfState'.lists) := by
  intro Hty
  unfold sentMsg sentSnapCert
  iintro ⟨-, -, -, (%Hn | H), -, -⟩
  · exact absurd Hty Hn
  · iexact H



/-- A message's snapshot certificate, from raft's (`isRaftMsg`'s abstraction and data
certificate). -/
theorem api_sentSnapCert (γ : Cluster) (N : Namespace) (E : CoPset) (HE : ↑N ⊆ E)
    (src : w64) (st : MsgSt) :
    ⊢ clusterInv (GF := GF) γ N -∗ isRaftMsg γ.raft src st ={E}=∗ sentSnapCert γ N st := by
  iintro #Hci #Hraft
  unfold sentSnapCert
  by_cases Hty : st.msg.Type' = MsgSnap
  rotate_left
  · imodintro; ileft; ipureintro; exact Hty
  ihave #Hdat := isRaftMsg_dat γ.raft src st $$ Hraft
  iunfold isRaftMsg at Hraft
  icases Hraft with ⟨-, ⟨%a, %Habs, #Hl⟩, -, -, -⟩
  have Hms : mtypeOf st.msg.Type' = some .snap := by rw [Hty]; exact mtypeOf_MsgSnap
  rcases Habs with ⟨Hn, -⟩ | ⟨ty0, Hty0, Hne0, -⟩ | ⟨sv, -, Hsv, rfl⟩
  · rw [Hn] at Hms; cases Hms
  · rw [Hty0] at Hms; cases Hms; exact absurd rfl Hne0
  simp only [Option.toList_some]
  ihave #Hx := (BigSepL.bigSepL_singleton (Φ := fun _ x => isMessageC (GF := GF) γ.raft x)).1 $$ Hl
  ihave #Hc := isMessageC_snap_cert γ.raft _ rfl $$ Hx
  iunfold msgDat at Hdat
  ihave #Hd := Hdat $$ %sv %(⟨Hty, Hsv⟩ : st.msg.Type' = MsgSnap ∧ st.snap = some sv)
  ihave #HD : raftSnapCertD γ.raft (snapTrip sv sv.Metadata'.ConfState'.lists) $$ []
  · unfold raftSnapCertD
    isplitr
    · iExactEq Hc
      unfold raftSnapCert; rfl
    · iExactEq Hd
      rfl
  imod snapshotCert_of_raft γ N E HE _ $$ Hci HD with #Hk
  imodintro
  iright
  iexists sv
  iframe Hk
  ipureintro; exact Hsv

-- (auth-lease S4, 2026-11-16) `UniNames.noSnap` (the cluster's names keep snapshots on) deleted: the
-- no-snapshot mode is the cluster's choice (L-r1); a sent `MsgSnap` is outside it (`isRaftMsg`).



end node

section nodeHeap2142
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- A `MsgApp` is from the node that sent it (`AppFrom`). -/
theorem sentMsg_appFrom_impl (γ : Cluster) (N : Namespace) (src : w64) (st : MsgSt) :
    sentMsg (GF := GF) γ N src st ⊢ ⌜AppFrom src st⌝ := by
  unfold sentMsg isRaftMsg
  iintro ⟨-, ⟨-, -, -, %H, -⟩, -⟩
  ipureintro; exact fun ht => H (Or.inl ht)




end nodeHeap2142

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
/-- (raft-final, phase 2) **A sent snapshot's index is below `2^61`**: its certificate's
`snapAtOk`, with the cluster's registry on (`UniNames`), gives `SnapListsOk`. -/
theorem sentMsg_snap_bound (γ : Cluster) (N : Namespace) (src : w64) (st : MsgSt) :
    st.msg.Type' = MsgSnap →
    sentMsg (GF := GF) γ N src st ⊢
      ⌜∃ sv, st.snap = some sv ∧ uint.Z sv.Metadata'.Index' < 2 ^ 61⌝ := by
  intro Hty
  iintro #Hs
  ihave ⟨%sv, %Hsv, #Hk⟩ := sentMsg_snapshot_impl γ N src st Hty $$ Hs
  iunfold sentMsg at Hs
  icases Hs with ⟨-, -, -, -, -, %HU, -⟩
  obtain ⟨⟨c0, g, ⟨⟨_, _, _, _, Hreg, _⟩, _⟩⟩, _⟩ := HU
  iunfold snapshotCert at Hk
  icases Hk with ⟨#Hc, -⟩
  iunfold raftSnapCert at Hc
  icases Hc with ⟨-, -, -, #Hat⟩
  iunfold snapAtOk at Hat
  icases Hat with (%Hn | ⟨%L, %M, -, -, %Hp⟩)
  · exact absurd Hn Hreg
  ipureintro
  have Hl := Hp.2.2.1
  exact ⟨sv, Hsv, Hl.2.2.2.2.2.2.2⟩



/-- (open) **What a sent message carries for its receiver's `Step`**: a forwarded proposal's tickets
(`stTks`). (raft-final, 2026-10-29, U7: the design's §2.9; until then also a `MsgReadIndex`'s read
credit, which the receiver now mints from its own receipt, `rdPool`.) -/
def msgCredits (γ : Cluster) (_N : Namespace) (st : MsgSt) : IProp GF :=
  stTks γ.raft st


/-- (open) **A message's snapshot local to the node `id`** (2026-11-01, J8a; raft's `snapLocal`, at
the directory the client chose for `id`, `Cluster.snapLoc`): what `node.Step` takes of a message with
a `MsgSnap` beside its certificate, and a `Ready` handing that snapshot out gives back. -/
def snapLocalMsg (γ : Cluster) (id : w64) (st : MsgSt) : IProp GF :=
  iprop(□ ∀ sv : SnapshotM, ⌜st.msg.Type' = MsgSnap ∧ st.snap = some sv⌝ -∗
    snapLocal γ.raft id sv.Metadata'.Index')

instance snapLocalMsg_persistent (γ : Cluster) (id : w64) (st : MsgSt) :
    Persistent (snapLocalMsg (GF := GF) γ id st) := by
  unfold snapLocalMsg; infer_instance


end node

section nodeHeap2196
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (open) A `Ready`'s storage part (the draft's `readySnap`). -/
def readySnap (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready) (st : NodeDriverState)
    (ce : List LogEntry) (es : List EntryM) : Option SnapLoan → IProp GF
  | none => iprop(⌜rd.Snapshot' = null⌝ ∗ appendRight st.storage es ∗
      ceFrozen st.storage st.delivered.length (LogEntry.toEntries ce st.delivered.length) es ∗
      -- (raft-final phase 2, for kvreconf) the batch's indices consecutive, and the committed
      -- entries at or past its first index the batch's (`readyRest_indices`, `readyRest_ceInBatch`)
      ⌜∀ e0, es.head? = some e0 →
        (∀ (j : Nat) (e : EntryM), es[j]? = some e → uint.nat e.Index' = uint.nat e0.Index' + j) ∧
        (∀ (j : Nat) (e : LogEntry), ce[j]? = some e →
          uint.nat e0.Index' ≤ st.delivered.length + 1 + j →
          (es[st.delivered.length + 1 + j - uint.nat e0.Index']?).map LogEntry.ofEntryM = some e)⌝)
  | some l => iprop(
      ⌜l.dlv = LogEntry.toEntries (strip l.dlv) 0 ∧ l.ptr = rd.Snapshot' ∧ ce = [] ∧
        st.delivered <+: strip l.dlv ∧ st.delivered.length < l.dlv.length ∧
        l.dlv.length = uint.nat l.snap.Metadata'.Index' ∧ 0 < uint.Z l.snap.Metadata'.Index' ∧
        uint.Z l.snap.Metadata'.Index' < 2 ^ 61 ∧ uint.Z l.fl ≤ uint.Z l.snap.Metadata'.Index' ∧
        LogIndicesOk (snapId l.snap) es⌝ ∗
      ownSnapS l.ptr (DFrac.own (1 : Qp).half) l.snap ∗ isCommittedLogLb γ (strip l.dlv) ∗
      snapshotCert γ N (snapTrip l.snap l.snap.Metadata'.ConfState'.lists) ∗
      (∃ (k : Nat) (old : List EntryM), ⌜k ≤ uint.nat l.snap.Metadata'.Index'⌝ ∗
        storLog st.storage k (DFrac.own 1) old ∗ storEnd st.storage (k + old.length)) ∗
      nodeAppliedLbU γ st.key (uint.nat l.snap.Metadata'.Index') ∗
      nodeCommitLbU γ st.key (uint.nat l.snap.Metadata'.Index') ∗
      -- (2026-11-01, J8a) the snapshot local to the node (raft's `snapLocal`, `snapLocalMsg`)
      (snapLocal γ.raft id l.snap.Metadata'.Index' ∗ restoredSnapSource γ.raft id (snapId l.snap) ∗ snapStepped γ.raft id true) ∗
      -- (2026-11-01, J8b) past the bootstrap log: `restore` takes only an index above the commit
      -- index, which starts at the bootstrap log's length
      ⌜(γ.raft.reBoot.length : Int) < uint.Z l.snap.Metadata'.Index'⌝ ∗
      -- (auth-lease S4, 2026-11-16, L-r3) outside the cluster's no-snapshot mode (`clusterNoSnap`)
      ⌜¬ γ.raft.reNoSnap = true⌝)




end nodeHeap2196

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2230
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (raft-entsize §2, 2026-11-09) **A message a `Ready` hands out** (the draft's `msgOut`): owned at
`dq` holding `st`, at a content raft pinned, in the handed-out set (`msgOutR`). -/
def msgOutU (γ : Cluster) (l : Loc) (dq : DFrac) (st : MsgSt) : IProp GF := msgOutR γ.raft l dq st




end nodeHeap2230

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2236
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (raft-entsize §2, 2026-11-09) **A `Ready`'s entries** (the draft's `readyEnts`, persistent): the
read-only slice `s` of entry objects, each at a content in the handed-out set, holding `es`. -/
def readyEntsU (γ : Cluster) (s : GoSlice) (es : List EntryM) : IProp GF :=
  iprop(∃ (els : List Loc) (cs : List EntryC), s ↦*□ els ∗
    ([∗list] p;c ∈ els;cs, entPtsCC p DFrac.discard c ∗ outEntR γ.raft p c) ∗
    ⌜cs.map EntryC.model = es⌝)




end nodeHeap2236

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2489
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

instance readyEntsU_persistent (γ : Cluster) (s : GoSlice) (es : List EntryM) :
    Persistent (readyEntsU (GF := GF) γ s es) := by
  unfold readyEntsU; infer_instance




end nodeHeap2489

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2251
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (open) **The rest of a `Ready`** (the draft's `readyRest`). -/
def readyRest (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready) (st : NodeDriverState)
    (ce : List LogEntry) (es : List EntryM) (h : HardStateM) (L : Option SnapLoan)
    (ms : List QMsg) (ss : Option (w64 × StateType)) : IProp GF :=
  iprop(readyEntsU γ rd.Entries' es ∗
    rd.Messages' ↦* ms.map QMsg.loc ∗
    ([∗list] q ∈ ms, msgOutU γ q.loc (readyDq q.st) q.st ∗ msgCredits γ N q.st) ∗
    -- (restart S7.3, 2026-11-14) each message's `MsgSnap` facts (`snapToOk`: not to the node, to a
    -- voter or learner of a committed log's configuration), before the batch is durable
    ([∗list] q ∈ ms, snapToOk γ.raft id q.st) ∗
    hsOptC rd.HardState' h ∗ softStateIs rd.SoftState' ss ∗
    ⌜∃ Lx : Int, Lx < 2 ^ 64 ∧
      (∀ e0, es.head? = some e0 → uint.Z e0.Index' + (es.length : Int) ≤ Lx + 1) ∧
      ((st.delivered ++ ce).length : Int) ≤ Lx ∧
      Lx < (receiptBound GF : Int) + γ.raft.reBoot.length⌝ ∗
    readySnap γ N id rd st ce es L ∗
    -- (2026-11-01, durability stage II (m)) what it is past, and within
    ⌜ReadyRestFacts st ce es h L⌝ ∗
    -- (2026-11-29) the batch's durable log through its commit index, committed (`pendBatch_committed`)
    (∃ fp : List EntryM,
      ⌜FullOk (readyDurable st.durable (phsNext st.hardState h) L es).base fp ∧
        uint.nat (readyDurable st.durable (phsNext st.hardState h) L es).commit ≤
          (fp ++ (readyDurable st.durable (phsNext st.hardState h) L es).ents).length⌝ ∗
      isCommittedLogLb γ (strip ((fp ++ (readyDurable st.durable (phsNext st.hardState h) L es).ents).take
        (uint.nat (readyDurable st.durable (phsNext st.hardState h) L es).commit)))) ∗
    □ (⌜0 < γ.raft.reBoot.length ∧ ∃ role, ss = some (id, role)⌝ -∗ enteredPositive γ.raft id))




end nodeHeap2251

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
/-- (2026-11-01, durability stage I-3) The messages sent (the draft's `readyMsgs`). -/
def readyMsgs (γ : Cluster) (N : Namespace) (id : w64) (ms : List QMsg) : IProp GF :=
  iprop([∗list] q ∈ ms, sentMsg γ N id q.st)



end node

section nodeHeap2538
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

variable [CrashGS GF] in
/-- (2026-11-01, durability stage I-3) *Enter* while the generation runs (the API's
`readyEnterLive`; until 2026-11-22 the whole of `readyEnter`). -/
def readyEnterLiveFrom (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) (S0 : RaftState)
    (st' : NodeDriverState) (ms : List QMsg) : IProp GF :=
  iprop(∀ (E : CoPset) (q : Qp), ⌜↑N ⊆ E⌝ -∗ notCrashed -∗
    raftStateU γ id S0 ∗ nodeRunning n γ N q ={E}=∗
      notCrashed ∗ raftStateU γ id st'.durable ∗ nodeRunning n γ N q ∗ nodeDriver n γ N st' ∗
      readyMsgs γ N id ms)

variable [CrashGS GF] in
/-- *Enter* while the generation runs, from the client's durable state `st.durable`. -/
def readyEnterLive (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) (st st' : NodeDriverState)
    (ms : List QMsg) : IProp GF :=
  readyEnterLiveFrom n γ N id st.durable st' ms

variable [CrashGS GF] in
/-- (2026-11-22, `notes/raft-crash-law-design.md` (k)) *Enter* at a crash (the API's
`readyEnterCrash`): after the crash of the generation that ran node `n` (still running: a share of
its liveness, so the batch is its current generation's), the arm's crash token enters the batch and
gives the vacancy back (`raft_crash_enter`). -/
def readyEnterCrashFrom (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) (S0 : RaftState)
    (st' : NodeDriverState) : IProp GF :=
  iprop(∀ (E : CoPset) (x : CrashNames) (q : Qp), ⌜↑N ⊆ E⌝ -∗ crashed -∗ nodeCrashTokU γ id x -∗
    nodeArmU n γ x -∗ nodeRunning n γ N q -∗ raftStateU γ id S0 ={E}=∗
      raftStateU γ id st'.durable ∗ nodeVacantU γ id)

variable [CrashGS GF] in
/-- *Enter* at a crash, from the client's durable state `st.durable`. -/
def readyEnterCrash (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) (st st' : NodeDriverState) :
    IProp GF :=
  readyEnterCrashFrom n γ N id st.durable st'

variable [CrashGS GF] in
/-- (2026-11-01, durability stage I-3) *Enter* (the draft's `readyEnter`); (2026-11-22) live, or at a
crash (`readyEnterLive ∧ readyEnterCrash`). -/
def readyEnter (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) (st st' : NodeDriverState)
    (ms : List QMsg) : IProp GF :=
  iprop(readyEnterLive n γ N id st st' ms ∧ readyEnterCrash n γ N id st st')

-- (2026-11-03, R2b-1 stage 1: moved here from `InvApiView`, for `readyPost`)



end nodeHeap2538

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2289
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **The committed log delivered to node `n` extends `l`** (the draft's `deliveredLogLb`):
raft's lower bound (`dlvLb`) of the node's names (its table's, if dynamic), and committed. -/
def deliveredLogLb (n : NodeH) (γ : Cluster) (_N : Namespace) (l : List LogEntry) : IProp GF :=
  iprop((∃ (γn : NodeNames) (id : w64) (ds : List EntryM), ⌜NodeOk γ γn ∧ strip ds = l⌝ ∗
    EtcdGrove.isNodeChan γn id n.loc ∗ (⌜γn.mode.isDyn = false⌝ ∨ nodeTabOk γ n γn) ∗ dlvLb γn ds) ∗
    isCommittedLogLb γ l)




end nodeHeap2289

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2575
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

instance deliveredLogLb_persistent (n : NodeH) (γ : Cluster) (N : Namespace) (l : List LogEntry) :
    Persistent (deliveredLogLb (GF := GF) n γ N l) := by
  unfold deliveredLogLb; infer_instance




end nodeHeap2575

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2304
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem busy_isNode_lb (γn : NodeNames) (id : w64) (n : Loc) (ds es : List EntryM)
    (p : HardStateM) (L : Option SnapLoan) :
    nodeDriverBusy (GF := GF) γn id n ds es p L ⊢
      nodeDriverBusy γn id n ds es p L ∗ (EtcdGrove.isNodeChan γn id n ∗ dlvLb γn ds) := by
  unfold nodeDriverBusy
  iintro ⟨#Hn, #Hlb, Hr⟩
  iframe Hn Hlb Hr




end nodeHeap2304

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2314
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- Snapshot sources for the messages handed out by one node instance. -/
def snapSources (γ : Cluster) (n : NodeH) (id term : w64) (ms : List QMsg) (bound : Nat) (installed : Option w64 := none) : IProp GF :=
  iprop(∃ γn : NodeNames, nodeTabOk γ n γn ∗ readyMsgOrigins γ.raft id γn.sn ms ∗ handoutOrigins γ.raft id γn.sn term ms bound installed)




end nodeHeap2314

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2629
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

instance snapSources_persistent (γ : Cluster) (n : NodeH) (id term : w64) (ms : List QMsg) (bound : Nat) (installed : Option w64) :
    Persistent (snapSources (GF := GF) γ n id term ms bound installed) := by
  unfold snapSources
  haveI (γn : NodeNames) := nodeTabOk_persistent (GF := GF) γ n γn
  infer_instance




end nodeHeap2629

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2328
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (2026-11-29, #66 landing point A) `api_enter`'s snapshot resource. -/
def storGivenOpt (γn : NodeNames) (L : Option SnapLoan) : IProp GF :=
  match L with
  | none => iprop(True)
  | some l => storGiven γn.sn (uint.nat l.snap.Metadata'.Index')

/-- (2026-11-29, #66 landing point A) **The batch of a `Ready`, at write point `wp`** (the API's
`readyEnterAt`): what *enter* takes (`api_enter`'s resources: the node's records, the queued batch
with the entered maps it was cut from, `E0`), and, once the durable state was cut
(`readyEnterAtI_cut`), the cut's validity and the invariants of the state before the batch over
`E0`, which every later cut of it is built from. -/
def readyEnterAtI (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) (st st' : NodeDriverState)
    (ms : List QMsg) (wp : WritePt) : IProp GF :=
  iprop(∃ (γn : NodeNames) (ds' es : List EntryM) (L : Option SnapLoan) (W E0 : DurMaps) (nb : Nat),
    ⌜id = γn.id ∧ NodeOk γ γn ∧ UniNames γ N ∧ γ.raft.reNs = N .@ "raft" ∧ γn.stor = st'.storage ∧
      strip ds' = st'.delivered ∧ γn.mode.isDyn = true ∧ st'.handling = some (es, L) ∧
      st'.durable = readyDurable st.durable st'.hardState L es ∧
      DurTVLe st.durable st'.hardState.Term' st'.hardState.Vote' ∧
      γ.raft.reBoot.length ≤ uint.nat st'.hardState.Commit'⌝ ∗
    clusterInv γ N ∗ rdPool γ N ∗ isCommittedLogLb γ st'.delivered ∗
    hsCommitted γ N st'.hardState st'.delivered.length ∗ nodeTabOk γ n γn ∗
    storKeyNames st'.key γn.sn ∗ EtcdGrove.isNodeChan γn γn.id n.loc ∗
    nodeDriverBusy γn γn.id n.loc ds' es st'.hardState L ∗ storGivenOpt γn L ∗
    dghostVar γn.dur (DFrac.own (1 : Qp).half) (st.durable, st.role) ∗
    dghostVar γn.dur (DFrac.own (1 : Qp).half) (st.durable, st.role) ∗
    dghostVar γn.bw (DFrac.own (1 : Qp).half) (W, (st'.durable, st'.role)) ∗
    pendBatchAtE γn.raft γn.id γn.gen nb st'.durable W E0 ∗ slotHeadW γn.raft γn.id γn.gen nb ∗
    slotTail γn.raft γn.id γn.gen (nb + 1) ∗
    termLB γn.bud st'.durable.term ∗
    ([∗list] q ∈ ms, □ (durFrags γn.raft γn.id W -∗ releasedRaftMsg γn.raft γn.id q.st)) ∗
    ([∗list] q ∈ ms, termLB γn.bud q.st.msg.Term') ∗
    -- (2026-12-01, #66 tier 2, T2 stage 3) the lag cut's witness (`readyCut`'s), and the lag cuts
    lagWitD γn.raft γn.id st.durable st'.hardState.Term' (L.map (·.snap)) es ∗
    (⌜wp = WritePt.init⌝ ∨
      ⌜st.CutOkAt st' wp ∨ st.CutOkLag st' wp⌝ ∗ durPers γn.raft γn.id st.durable E0))

/-- What receiving a `Ready` gives (the draft's `readyGot`, `node.readyRecv.spec`'s
postcondition). -/
abbrev readyPost (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) (st : NodeDriverState)
    (rd : Ready) : IProp GF :=
  iprop(∃ (ce : List LogEntry) (es : List EntryM) (h : HardStateM) (L : Option SnapLoan)
      (ms : List QMsg) (ss : Option (w64 × StateType)),
    snapSources γ n id (phsNext st.hardState h).Term' ms (st.afterReady ce es h L ss).delivered.length (L.map (fun l => l.snap.Metadata'.Index')) ∗
    committedEntriesAt rd.CommittedEntries' st.delivered.length ce ∗
    isCommittedLogLb γ (st.delivered ++ ce) ∗
    (∃ rs, readStatesPts rd.ReadStates' rs ∗
      [∗list] s ∈ rs, readStateOk γ N s.RequestCtx' s.Index') ∗
    readyRest γ N id rd st ce es h L ms ss ∗
    (⌜roleAfter st.role ss = StateLeader⌝ -∗ readyMsgs γ N id ms) ∗
    readyEnterAtI n γ N id st (st.afterReady ce es h L ss) ms WritePt.init ∗
    -- (2026-11-03, R2b-1 stage 1) the delivered log after the `Ready` and its hard state's
    -- committed fact, without *enter*: a client that enters at its disk write needs them before
    deliveredLogLb n γ N (st.afterReady ce es h L ss).delivered ∗
    -- (keepfix (c) step 1, 2026-11-28: F1's bound in the zero case too, and F2's nonzero term)
    (⌜phsNext st.hardState h = hsZero ∧ ((st.afterReady ce es h L ss).delivered.length : Int) ≤
        uint.Z (phsNext st.hardState h).Commit'⌝ ∨
      committedAtTerm γ N (phsNext st.hardState h).Term' (phsNext st.hardState h).Commit' ∗
      ⌜((st.afterReady ce es h L ss).delivered.length : Int) ≤
        uint.Z (phsNext st.hardState h).Commit' ∧
        (0 < γ.raft.reBoot.length → 1 ≤ uint.Z (phsNext st.hardState h).Commit' →
          (phsNext st.hardState h).Term' ≠ W64 0)⌝))




end nodeHeap2328

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2349
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (2026-11-12, trace-check implementation step 1; the design's §3.1) **The driver's claim on the
tokens of a received `Ready`'s messages `ms`**: untraced nothing; traced, nothing claimed (`ms = []`)
or the element of node `n`'s escrow (`rtkElem`, at the names the node table records for `n`) of the
key recording `ms`. -/
def readyToksClaim (n : NodeH) (γ : Cluster) (_N : Namespace) (ms : List QMsg) : IProp GF :=
  match γ.raft.reTrace with
  | none => iprop(True)
  | some _ => iprop(⌜ms = []⌝ ∨ ∃ γn : NodeNames, ⌜NodeOk γ γn⌝ ∗ nodeTabOk γ n γn ∗ rtkElem γn.esc ms)




end nodeHeap2349

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2701
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem readyToksClaim_nil_impl (n : NodeH) (γ : Cluster) (N : Namespace) :
    ⊢ readyToksClaim (GF := GF) n γ N [] := by
  unfold readyToksClaim
  cases γ.raft.reTrace with
  | none => iintro; ipureintro; trivial
  | some _ => iintro; ileft; ipureintro; rfl




end nodeHeap2701

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2369
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- A `Ready`'s claim, from `readyP`'s gated element at the node's names. -/
theorem readyToksClaim_of_elem (n : NodeH) (γ : Cluster) (N : Namespace) (γn : NodeNames)
    (ms : List QMsg) (Hok : NodeOk γ γn) :
    ⊢ nodeTabOk (GF := GF) γ n γn -∗ gateTr γn.raft.reTrace (rtkElem γn.esc ms) -∗
      readyToksClaim n γ N ms := by
  iintro #Htab Hel
  unfold readyToksClaim gateTr
  rw [Hok.1]
  cases γ.raft.reTrace with
  | none => ipureintro; trivial
  | some _ =>
    iright
    iexists γn
    iframe Htab Hel
    ipureintro; exact Hok




end nodeHeap2369

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2387
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- The claim at `Advance`, at the names of the node the driver holds (its table entry). -/
theorem readyToksClaim_at (n : NodeH) (γ : Cluster) (N : Namespace) (γn : NodeNames)
    (ms : List QMsg) (Hok : NodeOk γ γn) :
    ⊢ nodeTabOk (GF := GF) γ n γn -∗ readyToksClaim n γ N ms -∗
      gateTr γn.raft.reTrace (rtkClaim γn.esc ms) := by
  iintro #Htab Hcl
  unfold readyToksClaim gateTr rtkClaim
  rw [Hok.1]
  cases γ.raft.reTrace with
  | none => ipureintro; trivial
  | some _ =>
    icases Hcl with (%Hnil | ⟨%γn', %Hok', #Htab', Hel⟩)
    · ileft; ipureintro; exact Hnil
    · iright
      ihave %Hcn := nodeTabOk_agree γ n γn γn' $$ Htab Htab'
      simp only [cfgNamesOf, Prod.mk.injEq] at Hcn
      have He : γn.esc = γn'.esc := RtkNames.tup_inj Hcn.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [He]; iexact Hel




end nodeHeap2387

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2408
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (2026-11-12, trace-check implementation step 1) What receiving a `Ready` gives, traced: `readyPost`
with the driver's claim on its messages (`readyToksClaim`) as its last conjunct, at `readyRest`'s
`ms` (the design's §3.1, Probe A's P2). -/
abbrev readyPostT (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) (st : NodeDriverState)
    (rd : Ready) : IProp GF :=
  iprop(∃ (ce : List LogEntry) (es : List EntryM) (h : HardStateM) (L : Option SnapLoan)
      (ms : List QMsg) (ss : Option (w64 × StateType)),
    snapSources γ n id (phsNext st.hardState h).Term' ms (st.afterReady ce es h L ss).delivered.length (L.map (fun l => l.snap.Metadata'.Index')) ∗
    committedEntriesAt rd.CommittedEntries' st.delivered.length ce ∗
    isCommittedLogLb γ (st.delivered ++ ce) ∗
    (∃ rs, readStatesPts rd.ReadStates' rs ∗
      [∗list] s ∈ rs, readStateOk γ N s.RequestCtx' s.Index') ∗
    readyRest γ N id rd st ce es h L ms ss ∗
    (⌜roleAfter st.role ss = StateLeader⌝ -∗ readyMsgs γ N id ms) ∗
    readyEnterAtI n γ N id st (st.afterReady ce es h L ss) ms WritePt.init ∗
    deliveredLogLb n γ N (st.afterReady ce es h L ss).delivered ∗
    -- (keepfix (c) step 1, 2026-11-28: F1's bound in the zero case too, and F2's nonzero term)
    (⌜phsNext st.hardState h = hsZero ∧ ((st.afterReady ce es h L ss).delivered.length : Int) ≤
        uint.Z (phsNext st.hardState h).Commit'⌝ ∨
      committedAtTerm γ N (phsNext st.hardState h).Term' (phsNext st.hardState h).Commit' ∗
      ⌜((st.afterReady ce es h L ss).delivered.length : Int) ≤
        uint.Z (phsNext st.hardState h).Commit' ∧
        (0 < γ.raft.reBoot.length → 1 ≤ uint.Z (phsNext st.hardState h).Commit' →
          (phsNext st.hardState h).Term' ≠ W64 0)⌝) ∗
    readyToksClaim n γ N ms)




end nodeHeap2408

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2818
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- The untraced post: the claim dropped. -/
theorem readyPostT_post (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) (st : NodeDriverState)
    (rd : Ready) : readyPostT (GF := GF) n γ N id st rd ⊢ readyPost n γ N id st rd := by
  iintro ⟨%ce, %es, %h, %L, %ms, %ss, #Hsrcs, H1, H2, H3, H4, H5, H6, H7, H8, -⟩
  iexists ce, es, h, L, ms, ss
  iframe Hsrcs H1 H2 H3 H4 H5 H6 H7 H8




end nodeHeap2818

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2827
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **Receiving a `Ready`** (the draft's `node.readyRecv`). -/
abbrev node.readyRecv.spec : Prop :=
  ∀ (n : NodeH) (ch : Loc) (γ : Cluster) (N : Namespace) (id : w64) (st : NodeDriverState),
  st.handling = none →
  {{ isReadyChan (GF := GF) n γ N ch ∗ isNode n γ N id ∗ nodeDriver n γ N st }}
    (App (Val (chan.receive Ready.ty)) (Val #ch))
  {{ (rd : Ready), RET (PairV #rd #true); readyPost n γ N id st rd }}




end nodeHeap2827

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2448
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- A message a `Ready` hands out, as the client sees it. (raft-final, phase 2: with the read
credits' exchange and the cluster's names, which `sentMsg` carries; the message's read credit, which
the receiver now mints for itself, is dropped.) -/
theorem api_msg (γ : Cluster) (N : Namespace) (E : CoPset) (HE : ↑N ⊆ E) (γn : NodeNames)
    (Hγr : γn.raft = γ.raft) (Hγb : γn.bud = γ.bud) (HU : UniNames γ N) (q : QMsg) :
    ⊢ clusterInv (GF := GF) γ N -∗ rdPool γ N -∗
      (msgOwn q.loc (readyDq q.st) q.st ∗ releasedRaftMsg γn.raft γn.id q.st ∗
        termLB γn.bud q.st.msg.Term') -∗
      stTks γn.raft q.st ={E}=∗
      msgOwn q.loc (readyDq q.st) q.st ∗ sentMsg γ N γn.id q.st ∗ msgCredits γ N q.st := by
  iintro #Hci #Hpool ⟨Ho, #Hraft, #Htlb⟩ Htk
  iunfold releasedRaftMsg at Hraft
  icases Hraft with ⟨#Hraft, #Hentered, #Hwire⟩
  ihave #Hraft' : isRaftMsg γ.raft γn.id q.st $$ []
  · rw [← Hγr]; iexact Hraft
  imod api_sentSnapCert γ N E HE γn.id q.st $$ Hci Hraft' with #Hsc
  imodintro
  iframe Ho
  unfold sentMsg msgCredits
  rw [← Hγr, ← Hγb]
  iframe Hci Htlb Htk Hraft Hsc Hpool Hentered Hwire
  ipureintro; exact HU




end nodeHeap2448

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2471
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- The messages a `Ready` hands out, as the client sees them. -/
theorem api_msgs (γ : Cluster) (N : Namespace) (E : CoPset) (HE : ↑N ⊆ E) (γn : NodeNames)
    (Hγr : γn.raft = γ.raft) (Hγb : γn.bud = γ.bud) (HU : UniNames γ N) (ms : List QMsg) :
    ⊢ clusterInv (GF := GF) γ N -∗ rdPool γ N -∗
      ([∗list] q ∈ ms, msgOwn q.loc (readyDq q.st) q.st ∗ releasedRaftMsg γn.raft γn.id q.st ∗
        termLB γn.bud q.st.msg.Term') -∗
      ([∗list] q ∈ ms, stTks γn.raft q.st) ={E}=∗
      [∗list] q ∈ ms, msgOwn q.loc (readyDq q.st) q.st ∗ sentMsg γ N γn.id q.st ∗
        msgCredits γ N q.st := by
  induction ms with
  | nil =>
    iintro #_ #_ - -
    imodintro
    iapply (BigSepL.bigSepL_nil (Φ := fun _ (q : QMsg) => iprop(msgOwn (GF := GF) q.loc
      (readyDq q.st) q.st ∗ sentMsg γ N γn.id q.st ∗ msgCredits γ N q.st))).2
    iempintro
  | cons q ms ih =>
    iintro #Hci #Hpool Hmo Htks
    icases BigSepL.bigSepL_cons.1 $$ Hmo with ⟨Hm1, Hmo⟩
    icases BigSepL.bigSepL_cons.1 $$ Htks with ⟨Ht1, Htks⟩
    imod api_msg γ N E HE γn Hγr Hγb HU q $$ Hci Hpool Hm1 Ht1 with H1
    imod ih $$ Hci Hpool Hmo Htks with H
    imodintro
    iapply BigSepL.bigSepL_cons.2
    iframe H1 H

-- (stage II(g): moved here from `InvApiView.lean`, for `readyRecv_open`)



end nodeHeap2471

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2500
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (stage II helper) A certified term is raft's reading of the contract's `DL` (`raftDL`'s first
disjunct). -/
theorem raftDL_of_key (sn : StorNames) (i : Nat) (t : w64) :
    (i ↪[sn.gd]□ t : IProp GF) ⊢ raftDL sn i t := by
  unfold raftDL; iintro #H; ileft; iexact H




end nodeHeap2500

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2508
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (stage II helper) The certified terms of a committed log `ds` give `raftDL` of each entry of
what the client sees of it. -/
theorem dlvKeys_raftDL (sn : StorNames) (ds : List EntryM) :
    dlvKeys (GF := GF) sn ds ⊢
      [∗list] j ↦ e ∈ LogEntry.toEntries (strip ds) 0, raftDL sn (j + 1) e.Term' := by
  have Hm : (LogEntry.toEntries (strip ds) 0).map (fun e : EntryM => e.Term') =
      ds.map (fun e : EntryM => e.Term') := by
    apply List.ext_getElem?
    intro k
    rw [List.getElem?_map, List.getElem?_map, toEntries_getElem?]
    unfold strip
    rw [List.getElem?_map]
    cases ds[k]? <;> rfl
  have h1 := BigSepL.bigSepL_map (fun e : EntryM => e.Term')
    (Φ := fun j (t : w64) => raftDL (GF := GF) sn (j + 1) t) (l := LogEntry.toEntries (strip ds) 0)
  have h2 := BigSepL.bigSepL_map (fun e : EntryM => e.Term')
    (Φ := fun j (t : w64) => raftDL (GF := GF) sn (j + 1) t) (l := ds)
  rw [← h1, Hm, h2]
  unfold dlvKeys dlvKeysAt
  apply BigSepL.bigSepL_mono
  intro k x _
  rw [show 0 + k + 1 = k + 1 by omega]
  exact raftDL_of_key sn (k + 1) x.Term'




end nodeHeap2508

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2534
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (stage II helper) A committed log with raft's certified terms under the key's names is
committed for the key's storage. -/
theorem nodeCommitLbU_of_dlvLb (γ : Cluster) (K : GName) (γn : NodeNames) (ds : List EntryM) :
    storKeyNames (GF := GF) K γn.sn ∗ dlvLb γn ds ∗ isCommittedLogLb γ (strip ds) ⊢
      nodeCommitLbU γ K (strip ds).length := by
  unfold nodeCommitLbU dlvLb
  iintro ⟨#Hk, ⟨-, #Hd⟩, #Hc⟩
  iright; iexists γn.sn, strip ds
  iframe Hk Hc
  isplitr; · ipureintro; exact Nat.le_refl _
  iapply dlvKeys_raftDL $$ Hd




end nodeHeap2534

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
/-- (2026-11-01, durability stage II(g) helper) A `Ready`'s messages, each `sentMsg`, from their raft
facts and their terms' bounds. -/
theorem api_sentMsgs (γ : Cluster) (N : Namespace) (E : CoPset) (HE : ↑N ⊆ E) (γn : NodeNames)
    (Hγr : γn.raft = γ.raft) (Hγb : γn.bud = γ.bud) (HU : UniNames γ N) (ms : List QMsg) :
    ⊢ clusterInv (GF := GF) γ N -∗ rdPool γ N -∗
      ([∗list] q ∈ ms, releasedRaftMsg γn.raft γn.id q.st) -∗
      ([∗list] q ∈ ms, termLB γn.bud q.st.msg.Term') ={E}=∗
      [∗list] q ∈ ms, sentMsg γ N γn.id q.st := by
  induction ms with
  | nil =>
    iintro #_ #_ - -
    imodintro
    iapply (BigSepL.bigSepL_nil (Φ := fun _ (q : QMsg) => iprop(sentMsg (GF := GF) γ N γn.id q.st))).2
    iempintro
  | cons q ms ih =>
    iintro #Hci #Hpool Hr Ht
    icases BigSepL.bigSepL_cons.1 $$ Hr with ⟨#Hr1, Hr⟩
    icases BigSepL.bigSepL_cons.1 $$ Ht with ⟨#Ht1, Ht⟩
    ihave #Hrel : releasedRaftMsg γ.raft γn.id q.st $$ []
    · rw [← Hγr]; iexact Hr1
    iunfold releasedRaftMsg at Hrel
    icases Hrel with ⟨#Hraft', #Hentered, #Hwire⟩
    imod api_sentSnapCert γ N E HE γn.id q.st $$ Hci Hraft' with #Hsc
    imod ih $$ Hci Hpool Hr Ht with H
    imodintro
    iapply BigSepL.bigSepL_cons.2
    iframe H
    unfold sentMsg
    rw [← Hγb]
    iframe Hci Ht1 Hraft' Hsc Hpool Hentered Hwire
    ipureintro; exact HU



end node

section nodeHeap2580
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (stage II(g) helper) A `Ready`'s messages' ownership with their credits, and their terms'
bounds apart. -/
theorem readyMsgs_own_split (γ : Cluster) (N : Namespace) (γn : NodeNames)
    (Hγr : γn.raft = γ.raft) (ms : List QMsg) :
    ⊢ ([∗list] q ∈ ms, msgOwnZ (GF := GF) γn.raft.maxData.isSome q.loc (readyDq q.st) q.st ∗
        termLB γn.bud q.st.msg.Term') -∗
      ([∗list] q ∈ ms, stTks γn.raft q.st) -∗
      ([∗list] q ∈ ms, msgOwnZ γ.raft.maxData.isSome q.loc (readyDq q.st) q.st ∗ msgCredits γ N q.st) ∗
      [∗list] q ∈ ms, termLB γn.bud q.st.msg.Term' := by
  rw [← Hγr]
  induction ms with
  | nil =>
    iintro - -
    isplitl []
    · iapply (BigSepL.bigSepL_nil (Φ := fun _ (q : QMsg) => iprop(msgOwnZ (GF := GF)
        γn.raft.maxData.isSome q.loc (readyDq q.st) q.st ∗ msgCredits γ N q.st))).2
      iempintro
    · iapply (BigSepL.bigSepL_nil (Φ := fun _ (q : QMsg) => iprop(termLB (GF := GF) γn.bud
        q.st.msg.Term'))).2
      iempintro
  | cons q ms ih =>
    iintro Hm Ht
    icases BigSepL.bigSepL_cons.1 $$ Hm with ⟨⟨Ho, #Hl⟩, Hm⟩
    icases BigSepL.bigSepL_cons.1 $$ Ht with ⟨Ht1, Ht⟩
    icases ih $$ Hm Ht with ⟨Hm, Hls⟩
    isplitl [Ho Ht1 Hm]
    · iapply BigSepL.bigSepL_cons.2
      iframe Hm Ho
      unfold msgCredits; rw [← Hγr]; iexact Ht1
    · iapply BigSepL.bigSepL_cons.2
      iframe Hl Hls




end nodeHeap2580

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2614
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (raft-entsize §2) **A `Ready`'s entry objects into the handed-out set**, each at its content
(out_size C3: sized under the cluster's flag, `entRZ`, which the set's size fact takes). -/
theorem entsOut_insert (γ : Cluster) (E : CoPset) (HE : ↑(raftOutN γ.raft) ⊆ E) :
    ∀ (ls : List Loc) (es : List EntryM),
    ⊢ raftOutInv (GF := GF) γ.raft -∗ ([∗list] l;e ∈ ls;es, entRZ γ.raft.maxData.isSome l e) ={E}=∗
      ∃ cs : List EntryC, ([∗list] p;c ∈ ls;cs, entPtsCC p DFrac.discard c ∗ outEntR γ.raft p c) ∗
        ⌜cs.map EntryC.model = es⌝
  | [], es => by
    iintro #_ H
    ihave %He := BigSepL2.bigSepL2_nil_inv_left $$ H
    subst He
    imodintro
    iexists []
    isplitl
    · iapply BigSepL2.bigSepL2_nil.2; iempintro
    · ipureintro; rfl
  | l :: ls, es => by
    iintro #Hinv H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%e, %es', %He, #H1, H⟩
    subst He
    iunfold entRZ at H1
    icases H1 with ⟨%c, #Hc, %Hm⟩
    obtain ⟨Hm, Hsz⟩ := Hm
    ihave #Hc : entPtsCC l DFrac.discard c $$ []
    · iunfold entPtsCC; iunfold entRoC at Hc; iexact Hc
    imod raftOutInv_insert γ.raft (.inr (l, c)) E HE (fun b hb => Hsz (by rw [hb]; rfl)) $$ Hinv
      with #Ho
    imod entsOut_insert γ E HE ls es' $$ Hinv H with ⟨%cs, H, %Hcs⟩
    imodintro
    iexists c :: cs
    isplitl
    · iapply BigSepL2.bigSepL2_cons.2
      iframe H
      iframe Hc Ho
    · ipureintro; simp only [List.map_cons, Hcs, Hm]




end nodeHeap2614

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2652
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (raft-entsize §2) **A `Ready`'s entries handed out** (`readyEntsU`), from the sized form (out_size
C3). -/
theorem readyEntsU_intro (γ : Cluster) (E : CoPset) (HE : ↑(raftOutN γ.raft) ⊆ E) (s : GoSlice)
    (es : List EntryM) :
    ⊢ raftOutInv (GF := GF) γ.raft -∗ entsROz γ.raft.maxData.isSome s es ={E}=∗ readyEntsU γ s es := by
  iintro #Hinv H
  unfold entsROz entsPtsZ
  icases H with ⟨%ls, #Hs, #H⟩
  imod entsOut_insert γ E HE ls es $$ Hinv H with ⟨%cs, #H, %Hcs⟩
  imodintro
  unfold readyEntsU
  iexists ls, cs
  iframe Hs H
  ipureintro; exact Hcs




end nodeHeap2652

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2669
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (raft-entsize §2) Entry objects at their contents are today's read-only entries. -/
theorem entsCC_entRO (γ : Cluster) :
    ∀ (ls : List Loc) (cs : List EntryC),
    ([∗list] p;c ∈ ls;cs, entPtsCC (GF := GF) p DFrac.discard c ∗ outEntR γ.raft p c) ⊢
      [∗list] l;e ∈ ls;cs.map EntryC.model, entRO l e
  | [], cs => by
    iintro H
    ihave %Hc := BigSepL2.bigSepL2_nil_inv_left $$ H
    subst Hc
    simp only [List.map_nil]
    iapply BigSepL2.bigSepL2_nil.2; iempintro
  | l :: ls, cs => by
    iintro H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%c, %cs', %Hc, ⟨H1, -⟩, H⟩
    subst Hc
    simp only [List.map_cons]
    iapply BigSepL2.bigSepL2_cons.2
    isplitl [H1]
    · simp only [entRO]
      iapply (entPts_iff_CC l DFrac.discard c.model).2
      iexists c
      iframe H1
      ipureintro; rfl
    · iapply entsCC_entRO γ ls cs' $$ H




end nodeHeap2669

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2696
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (raft-entsize §2) A `Ready`'s entries handed out are today's read-only entries. -/
theorem readyEntsU_entsRO (γ : Cluster) (s : GoSlice) (es : List EntryM) :
    readyEntsU (GF := GF) γ s es ⊢ entsRO s es := by
  unfold readyEntsU entsRO entsPts
  iintro ⟨%ls, %cs, #Hs, #H, %Hcs⟩
  iexists ls
  iframe Hs
  subst Hcs
  iapply entsCC_entRO γ ls cs $$ H




end nodeHeap2696

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2708
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- A read-only entry object at a content is frozen at it (the same predicate). -/
theorem entPtsCC_discard_entRoC (l : Loc) (c : EntryC) :
    entPtsCC (GF := GF) l DFrac.discard c ⊢ entRoC l c := by
  unfold entPtsCC entRoC; exact .rfl




end nodeHeap2708

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2715
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (out_size C3) Handed-out entry objects are frozen at their contents, each of bounded size in a
cluster with a bound on proposed data (`outEntR_size`). -/
theorem entsCC_sized (γ : Cluster) (b : Nat) (hmd : γ.raft.maxData = some b) :
    ∀ (ls : List Loc) (cs : List EntryC),
    ([∗list] p;c ∈ ls;cs, entPtsCC (GF := GF) p DFrac.discard c ∗ outEntR γ.raft p c) ⊢
      ([∗list] l;c ∈ ls;cs, entRoC l c) ∗ ⌜∀ c ∈ cs, entSizeOk c⌝
  | [], cs => by
    iintro H
    ihave %Hc := BigSepL2.bigSepL2_nil_inv_left $$ H
    subst Hc
    isplitl
    · iapply BigSepL2.bigSepL2_nil.2; iempintro
    · ipureintro; intro c hc; cases hc
  | l :: ls, cs => by
    iintro H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%c, %cs', %Hc, ⟨#H1, #Ho⟩, H⟩
    subst Hc
    ihave %Hsz := outEntR_size γ.raft l c b $$ Ho
    icases entsCC_sized γ b hmd ls cs' $$ H with ⟨H, %Hs⟩
    isplitl
    · iapply BigSepL2.bigSepL2_cons.2
      iframe H
      iapply entPtsCC_discard_entRoC l c $$ H1
    · ipureintro
      intro c' hc'
      rcases List.mem_cons.1 hc' with h | h
      · subst h; exact Hsz hmd
      · exact Hs c' h




end nodeHeap2715

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2746
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (out_size C3) **A `Ready`'s entries, sized** in a cluster with a bound on proposed data: the slice
of objects frozen at contents of bounded size holding `es`. -/
theorem readyEntsU_sized (γ : Cluster) (s : GoSlice) (es : List EntryM) (b : Nat)
    (hmd : γ.raft.maxData = some b) :
    readyEntsU (GF := GF) γ s es ⊢
      ∃ (ls : List Loc) (cs : List EntryC), s ↦*□ ls ∗ ([∗list] l;c ∈ ls;cs, entRoC l c) ∗
        ⌜cs.map EntryC.model = es ∧ ∀ c ∈ cs, entSizeOk c⌝ := by
  unfold readyEntsU
  iintro ⟨%ls, %cs, #Hs, #H, %Hcs⟩
  icases entsCC_sized γ b hmd ls cs $$ H with ⟨#H, %Hsz⟩
  iexists ls, cs
  iframe Hs H
  ipureintro; exact ⟨Hcs, Hsz⟩




end nodeHeap2746

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap2762
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (raft-entsize §2) **A `Ready`'s messages into the handed-out set**, each at a content raft pins
(out_size C3: held at it, `msgOwnZ`; until then owned with its `snapUf`). -/
theorem msgOuts_insert (γ : Cluster) (N : Namespace) (E : CoPset) (HE : ↑(raftOutN γ.raft) ⊆ E) :
    ∀ ms : List QMsg,
    ⊢ raftOutInv (GF := GF) γ.raft -∗
      ([∗list] q ∈ ms, msgOwnZ γ.raft.maxData.isSome q.loc (readyDq q.st) q.st ∗
        msgCredits γ N q.st) ={E}=∗
      [∗list] q ∈ ms, msgOutU γ q.loc (readyDq q.st) q.st ∗ msgCredits γ N q.st
  | [] => by
    iintro #_ -
    imodintro
    iapply (BigSepL.bigSepL_nil (Φ := fun _ (q : QMsg) => iprop(msgOutU (GF := GF) γ q.loc
      (readyDq q.st) q.st ∗ msgCredits γ N q.st))).2
    iempintro
  | q :: ms => by
    iintro #Hinv H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨Ho, Hc⟩, H⟩
    imod msgOutR_intro γ.raft q.loc (readyDq q.st) q.st E HE $$ Hinv Ho with Ho
    imod msgOuts_insert γ N E HE ms $$ Hinv H with H
    imodintro
    iapply BigSepL.bigSepL_cons.2
    iframe H Hc
    unfold msgOutU; iexact Ho



end nodeHeap2762

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
/-- (raft-entsize §2) The cluster's invariant holds the handed-out set's. -/
theorem clusterInv_out (γ : Cluster) (N : Namespace) :
    clusterInv (GF := GF) γ N ⊢ raftOutInv γ.raft := by
  unfold clusterInv
  iintro ⟨-, #Hc, -⟩
  iapply raftCommitInv_out $$ Hc


/-- (stage II(g) helper) The batch's fragments release its messages' raft facts. -/
theorem msgs_of_frags (γ : RaftNames) (id : w64) (W : DurMaps) (ms : List QMsg) :
    ⊢ durFrags (GF := GF) γ id W -∗
      ([∗list] q ∈ ms, □ (durFrags γ id W -∗ releasedRaftMsg γ id q.st)) -∗
      [∗list] q ∈ ms, releasedRaftMsg γ id q.st := by
  induction ms with
  | nil =>
    iintro - -
    iapply (BigSepL.bigSepL_nil (Φ := fun _ (q : QMsg) => iprop(releasedRaftMsg (GF := GF) γ id q.st))).2
    iempintro
  | cons q ms ih =>
    iintro #Hf Hw
    icases BigSepL.bigSepL_cons.1 $$ Hw with ⟨#Hw1, Hw⟩
    iapply BigSepL.bigSepL_cons.2
    isplitr [Hw]
    · iapply Hw1 $$ Hf
    · iapply ih $$ Hf Hw



/-- (stage II(g) helper) **The leader's law** at the receive: at role leader the cut's messages are
the raft node's outright (R9), so they are sent at once; otherwise the law is vacuous. -/
theorem api_leaderMsgs (γ : Cluster) (N : Namespace) (E : CoPset) (HE : ↑N ⊆ E) (γn : NodeNames)
    (Hγr : γn.raft = γ.raft) (Hγb : γn.bud = γ.bud) (HU : UniNames γ N) (ms : List QMsg)
    (b : Prop) [Decidable b] :
    ⊢ clusterInv (GF := GF) γ N -∗ rdPool γ N -∗
      □ (⌜b⌝ -∗ [∗list] q ∈ ms, releasedRaftMsg γn.raft γn.id q.st) -∗
      ([∗list] q ∈ ms, termLB γn.bud q.st.msg.Term') ={E}=∗
      □ (⌜b⌝ -∗ readyMsgs γ N γn.id ms) := by
  iintro #Hci #Hpool #Hl #Ht
  by_cases hb : b
  · ihave #Hr := Hl $$ %hb
    imod api_sentMsgs γ N E HE γn Hγr Hγb HU ms $$ Hci Hpool Hr Ht with #Hs
    imodintro
    imodintro
    iintro -
    unfold readyMsgs; iexact Hs
  · imodintro
    imodintro
    iintro %h
    exact absurd h hb



end node

section nodeHeap2839
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (stage II(g) helper) ***Enter*, built at the receive** from the busy token's pieces, both halves
of the recorded durable state, `run`'s half of the batch's maps, the queued batch and the messages'
facts behind its fragments. -/
theorem api_enter (n : NodeH) (γ : Cluster) (N : Namespace) (γn : NodeNames)
    (st st' : NodeDriverState) (S0 : RaftState) (ds' es : List EntryM) (L : Option SnapLoan) (ms : List QMsg)
    (S' : RaftState) (W : DurMaps)
    (Hnok : NodeOk γ γn) (HU : UniNames γ N) (HNs : γ.raft.reNs = N .@ "raft")
    (Hγs : γn.stor = st'.storage) (Hds : strip ds' = st'.delivered) (Hdyn : γn.mode.isDyn = true)
    (Hh : st'.handling = some (es, L)) (HS : st'.durable = S') :
    ⊢ clusterInv (GF := GF) γ N -∗ rdPool γ N -∗ isCommittedLogLb γ st'.delivered -∗
      hsCommitted γ N st'.hardState st'.delivered.length -∗
      nodeTabOk γ n γn -∗ storKeyNames st'.key γn.sn -∗ EtcdGrove.isNodeChan γn γn.id n.loc -∗
      nodeDriverBusy γn γn.id n.loc ds' es st'.hardState L -∗
      (match (generalizing := false) L with
        | none => iprop(True)
        | some l => storGiven γn.sn (uint.nat l.snap.Metadata'.Index')) -∗
      dghostVar γn.dur (DFrac.own (1 : Qp).half) (st.durable, st.role) -∗
      dghostVar γn.dur (DFrac.own (1 : Qp).half) (st.durable, st.role) -∗
      dghostVar γn.bw (DFrac.own (1 : Qp).half) (W, (S', st'.role)) -∗
      pendBatch γn.raft γn.id γn.gen S' W -∗
      termLB γn.bud S'.term -∗
      ([∗list] q ∈ ms, □ (durFrags γn.raft γn.id W -∗ releasedRaftMsg γn.raft γn.id q.st)) -∗
      ([∗list] q ∈ ms, termLB γn.bud q.st.msg.Term') -∗
      iprop(readyEnterLiveFrom n γ N γn.id S0 st' ms ∧ readyEnterCrashFrom n γ N γn.id S0 st') := by
  iintro #Hci #Hpool #Hlb #Hhc #Htab #Hkey #Hnode Hbusy Hgv Hd1 Hd2 Hbw Hpend #HtS'0 #Hmw #Htl
  isplit
  rotate_left
  · -- (2026-11-22) at a crash: the batch entered by the arm's token (`raft_crash_enter`)
    unfold readyEnterCrashFrom
    iintro %E %x %q %HE #Hc Htok #Harm Hrun Hrs
    iunfold raftStateU at Hrs
    icases Hrs with ⟨Hdg, #HtS, #Hbi⟩
    iunfold nodeRunning at Hrun
    icases Hrun with ⟨%γ1, %id1, %Hok1, #H1, #T1, Hl⟩
    icases isNode_id_agree γ1 γn id1 γn.id n.loc $$ H1 Hnode with %Hid1
    subst Hid1
    ihave %Hg1 := EtcdGrove.isNode_id γ1 γn.id n.loc $$ H1
    have Hr1 : γ1.raft = γ.raft := Hok1.1.1
    ihave %Hcn := nodeTabOk_agree γ n γ1 γn $$ T1 Htab
    have Hgen : γ1.gen = γn.gen := by
      simp only [cfgNamesOf, Prod.mk.injEq] at Hcn
      exact Hcn.2.2.2.2.2.2.2.2.2.2.1
    -- the token's arm is the node's
    ihave %Hx := nodeArmU_agree n γ x γ1.cx $$ Harm []
    · unfold nodeArmU; iexists γ1; iframe T1; ipureintro; rfl
    subst Hx
    iunfold EtcdGrove.nodeLiveRaw at Hl
    icases Hl with ⟨-, Hsl⟩
    ihave Hsl : genView γ.raft γn.id γ1.cx q.half γn.gen $$ [Hsl]
    · rw [← Hr1, ← Hg1, ← Hgen]; iexact Hsl
    have HrE : (↑(raftN γ.raft) : CoPset) ⊆ E := by
      intro p hp
      unfold raftN at hp; rw [HNs] at hp
      exact HE p (nclose_subseteq N "raft" p hp)
    ihave Hpend : pendBatch γ.raft γn.id γn.gen S' W $$ [Hpend]
    · rw [← Hnok.1]; iexact Hpend
    iunfold nodeCrashTokU at Htok
    imod raft_crash_enter E γ.raft γn.id S0 γ1.cx q.half γn.gen S' W HrE
      $$ Hc Htok Hdg Hsl Hpend with ⟨Hdg, Hslot⟩
    ihave #HtS' : termLB γ.bud S'.term $$ []
    · rw [← Hnok.2.1]; iexact HtS'0
    imodintro
    isplitl [Hdg]
    · unfold raftStateU
      rw [HS]
      iframe Hdg HtS' Hbi
    unfold nodeVacantU; iexact Hslot
  unfold readyEnterLiveFrom
  iintro %E %q %HE Hnc ⟨Hrs, Hrun⟩
  iunfold raftStateU at Hrs
  icases Hrs with ⟨Hdg, #HtS, #Hbi⟩
  iunfold nodeRunning at Hrun
  icases Hrun with ⟨%γ1, %id1, %Hok1, #H1, #T1, Hl⟩
  icases isNode_id_agree γ1 γn id1 γn.id n.loc $$ H1 Hnode with %Hid1
  subst Hid1
  ihave %Hg1 := EtcdGrove.isNode_id γ1 γn.id n.loc $$ H1
  have Hr1 : γ1.raft = γ.raft := Hok1.1.1
  -- the generations agree through the node table (`cfgNamesOf` records it)
  ihave %Hcn := nodeTabOk_agree γ n γ1 γn $$ T1 Htab
  have Hgen : γ1.gen = γn.gen := by
    simp only [cfgNamesOf, Prod.mk.injEq] at Hcn
    exact Hcn.2.2.2.2.2.2.2.2.2.2.1
  iunfold EtcdGrove.nodeLiveRaw at Hl
  icases Hl with ⟨Hlv, Hsl⟩
  ihave Hsl : genView γ.raft γn.id γ1.cx q.half γn.gen $$ [Hsl]
  · rw [← Hr1, ← Hg1, ← Hgen]; iexact Hsl
  have HrE : (↑(raftN γ.raft) : CoPset) ⊆ E := by
    intro p hp
    unfold raftN at hp; rw [HNs] at hp
    exact HE p (nclose_subseteq N "raft" p hp)
  ihave Hpend : pendBatch γ.raft γn.id γn.gen S' W $$ [Hpend]
  · rw [← Hnok.1]; iexact Hpend
  imod raft_enter E γ.raft γn.id S0 γ1.cx q.half γn.gen S' W HrE $$ Hnc Hdg Hsl Hpend
    with ⟨Hnc, Hdg, Hsl, Hfree, #Hfr⟩
  ihave #HtS' : termLB γ.bud S'.term $$ []
  · rw [← Hnok.2.1]; iexact HtS'0
  imod dghostVar_update_halves (st'.durable, st'.role) γn.dur _ _ $$ Hd1 Hd2 with ⟨Hd1, Hd2⟩
  ihave Hdw : dghostVar γn.dur (DFrac.own 1) (st'.durable, st'.role) $$ [Hd1 Hd2]
  · have hf := (dghostVar_fractional (GF := GF) γn.dur (st'.durable, st'.role)).fractional
      (1 : Qp).half (1 : Qp).half
    rw [Qp.half_add_half] at hf
    iapply hf.2
    iframe Hd1 Hd2
  ihave #Hrm : ([∗list] q ∈ ms, releasedRaftMsg γn.raft γn.id q.st) $$ []
  · iapply msgs_of_frags γn.raft γn.id W ms $$ [] Hmw
    rw [Hnok.1]; iexact Hfr
  imod api_sentMsgs γ N E HE γn Hnok.1 Hnok.2.1 HU ms $$ Hci Hpool Hrm Htl with #Hsm
  imodintro
  iframe Hnc
  isplitl [Hdg]
  · unfold raftStateU
    rw [HS]
    iframe Hdg HtS' Hbi
  isplitl [Hlv Hsl]
  · unfold nodeRunning
    iexists γ1, γn.id
    iframe H1 T1
    isplitr
    · ipureintro; exact Hok1
    unfold EtcdGrove.nodeLiveRaw
    iframe Hlv
    rw [Hr1, Hg1, Hgen]
    iexact Hsl
  isplitl [Hbusy Hdw Hbw Hgv Hfree]
  · unfold nodeDriver
    iexists γn, γn.id, ds'
    isplitr
    · ipureintro; exact ⟨Hnok, Hγs, Hds⟩
    iframe Hci Htab Hkey Hlb Hhc
    isplitr
    · ipureintro; exact Hdyn
    iright
    iexists es, L, W
    isplitr
    · ipureintro; exact Hh
    iframe Hbusy Hdw Hfr Hgv Hfree
    rw [HS]; iexact Hbw
  unfold readyMsgs
  iexact Hsm




/-- (#66 landing point A) **The batch at `WritePt.init`**, from `api_enter`'s resources (the receive). -/
theorem readyEnterAtI_intro (n : NodeH) (γ : Cluster) (N : Namespace) (γn : NodeNames)
    (st st' : NodeDriverState) (ds' es : List EntryM) (L : Option SnapLoan) (ms : List QMsg)
    (S' : RaftState) (W : DurMaps)
    (Hnok : NodeOk γ γn) (HU : UniNames γ N) (HNs : γ.raft.reNs = N .@ "raft")
    (Hγs : γn.stor = st'.storage) (Hds : strip ds' = st'.delivered) (Hdyn : γn.mode.isDyn = true)
    (Hh : st'.handling = some (es, L)) (HS : st'.durable = S')
    (HR : st'.durable = readyDurable st.durable st'.hardState L es)
    (Htv : DurTVLe st.durable st'.hardState.Term' st'.hardState.Vote' ∧
      γ.raft.reBoot.length ≤ uint.nat st'.hardState.Commit') :
    ⊢ clusterInv (GF := GF) γ N -∗ rdPool γ N -∗ isCommittedLogLb γ st'.delivered -∗
      hsCommitted γ N st'.hardState st'.delivered.length -∗
      nodeTabOk γ n γn -∗ storKeyNames st'.key γn.sn -∗ EtcdGrove.isNodeChan γn γn.id n.loc -∗
      nodeDriverBusy γn γn.id n.loc ds' es st'.hardState L -∗
      (match (generalizing := false) L with
        | none => iprop(True)
        | some l => storGiven γn.sn (uint.nat l.snap.Metadata'.Index')) -∗
      dghostVar γn.dur (DFrac.own (1 : Qp).half) (st.durable, st.role) -∗
      dghostVar γn.dur (DFrac.own (1 : Qp).half) (st.durable, st.role) -∗
      dghostVar γn.bw (DFrac.own (1 : Qp).half) (W, (S', st'.role)) -∗
      pendBatch γn.raft γn.id γn.gen S' W -∗
      termLB γn.bud S'.term -∗
      ([∗list] q ∈ ms, □ (durFrags γn.raft γn.id W -∗ releasedRaftMsg γn.raft γn.id q.st)) -∗
      ([∗list] q ∈ ms, termLB γn.bud q.st.msg.Term') -∗
      lagWitD γn.raft γn.id st.durable st'.hardState.Term' (L.map (·.snap)) es -∗
      readyEnterAtI n γ N γn.id st st' ms WritePt.init := by
  subst HS
  iintro #Hci #Hpool #Hlb #Hhc #Htab #Hkey #Hnode Hbusy Hgv Hd1 Hd2 Hbw Hpend #HtS #Hmw #Htl #Hlw
  unfold pendBatch
  icases Hpend with ⟨%nb, Hpa, #Hhd, Htl'⟩
  icases (pendBatchAt_E γn.raft γn.id γn.gen nb st'.durable W).1 $$ Hpa with ⟨%E0, Hpa⟩
  unfold readyEnterAtI
  iexists γn, ds', es, L, W, E0, nb
  isplitr
  · ipureintro; exact ⟨rfl, Hnok, HU, HNs, Hγs, Hds, Hdyn, Hh, HR, Htv⟩
  iframe Hci Hpool Hlb Hhc Htab Hkey Hnode Hbusy Hd1 Hd2 Hbw Hpa Hhd Htl' HtS Hmw Htl Hlw
  isplitl [Hgv]
  · unfold storGivenOpt; cases L <;> iexact Hgv
  ileft; ipureintro; rfl

/-- (#66 landing point A) **The batch at a write point enters** (live or at a crash) from the
durable state cut there: `api_enter` at the cut state. -/
theorem readyEnterAtI_from (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64)
    (st st' : NodeDriverState) (ms : List QMsg) (wp : WritePt) :
    readyEnterAtI (GF := GF) n γ N id st st' ms wp ⊢
      iprop(readyEnterLiveFrom n γ N id (st.cutState st' wp) st' ms ∧
        readyEnterCrashFrom n γ N id (st.cutState st' wp) st') := by
  unfold readyEnterAtI
  iintro ⟨%γn, %ds', %es, %L, %W, %E0, %nb, %Hp, #Hci, #Hpool, #Hlb, #Hhc, #Htab, #Hkey, #Hnode,
    Hbusy, Hgv, Hd1, Hd2, Hbw, Hpend, #Hhd, Htl, #HtS, #Hmw, #Htl', -, -⟩
  obtain ⟨Hid, Hnok, HU, HNs, Hγs, Hds, Hdyn, Hh, -⟩ := Hp
  subst Hid
  iapply api_enter n γ N γn st st' (st.cutState st' wp) ds' es L ms st'.durable W Hnok HU HNs Hγs
    Hds Hdyn Hh rfl $$ Hci Hpool Hlb Hhc Htab Hkey Hnode Hbusy [Hgv] Hd1 Hd2 Hbw [Hpend Htl] HtS
    Hmw Htl'
  · unfold storGivenOpt; cases L <;> iexact Hgv
  · unfold pendBatch
    iexists nb
    iframe Hhd Htl
    iapply (pendBatchAt_E γn.raft γn.id γn.gen nb st'.durable W).2
    iexists E0; iexact Hpend

/-- (#66 landing point A) At `WritePt.init`, the batch's *enter* (`readyEnter`). -/
theorem readyEnterAtI_init (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64)
    (st st' : NodeDriverState) (ms : List QMsg) :
    readyEnterAtI (GF := GF) n γ N id st st' ms WritePt.init ⊢ readyEnter n γ N id st st' ms := by
  refine (readyEnterAtI_from n γ N id st st' ms WritePt.init).trans ?_
  rw [NodeDriverState.cutState_init]
  exact .rfl

/-- (#66 landing point A) A cut point's state and the batch's, by `CutOkAt`. -/
theorem cutOkAt_states (st st' : NodeDriverState) (wp : WritePt) (es : List EntryM)
    (L : Option SnapLoan) (Hh : st'.handling = some (es, L))
    (HS : st'.durable = readyDurable st.durable st'.hardState L es) (Hc : st.CutOkAt st' wp) :
    st.cutState st' wp = st.durable.cutAt (L.map (·.snap)) es wp.k ∧
    st'.durable = st.durable.next st.durable.term st.durable.vote st'.hardState.Commit'
      (L.map (·.snap)) es ∧
    (wp.k = 0 ∨ wp.k < es.length) := by
  obtain ⟨Htv, Ht, Hv, es', L', Hh', Hsn, Hcut⟩ := Hc
  rw [Hh] at Hh'
  cases Hh'
  refine ⟨?_, ?_, Hcut⟩
  · unfold NodeDriverState.cutState
    rw [Hh]
    cases L <;> simp_all
  · rw [HS]; unfold readyDurable; rw [Ht, Hv]

/-- (#66 landing point A) **The cut law** (the API's `readyEnterAt_cut`): the durable state moves
from the cut at `wp` to the cut at a later point `wp'` that `CutOkAt` allows, the batch staying
queued (`raft_cutQ`), with a share of the node's liveness (the batch is its generation's). -/
theorem readyEnterAtI_cut (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64)
    (st st' : NodeDriverState) (ms : List QMsg) (wp wp' : WritePt) (E : CoPset) (q : Qp) :
    ↑N ⊆ E → st.CutOkAt st' wp' → wp.le wp' →
    ⊢ readyEnterAtI (GF := GF) n γ N id st st' ms wp -∗ notCrashed -∗
      raftStateU γ id (st.cutState st' wp) ∗ nodeRunning n γ N q ={E}=∗
      notCrashed ∗ readyEnterAtI n γ N id st st' ms wp' ∗
        raftStateU γ id (st.cutState st' wp') ∗ nodeRunning n γ N q := by
  intro HE Hc' _
  unfold readyEnterAtI
  iintro ⟨%γn, %ds', %es, %L, %W, %E0, %nb, %Hp, #Hci, #Hpool, #Hlb, #Hhc, #Htab, #Hkey, #Hnode,
    Hbusy, Hgv, Hd1, Hd2, Hbw, Hpend, #Hhd, Htl, #HtS, #Hmw, #Htl', #Hlw, Hbase⟩ Hnc ⟨Hrs, Hrun⟩
  obtain ⟨Hid, Hnok, HU, HNs, Hγs, Hds, Hdyn, Hh, HS, Hdtv⟩ := Hp
  subst Hid
  obtain ⟨Hst', HS', Hcut⟩ := cutOkAt_states st st' wp' es L Hh HS Hc'
  iunfold raftStateU at Hrs
  icases Hrs with ⟨Hdg, #HtS0, #Hbi⟩
  iunfold nodeRunning at Hrun
  icases Hrun with ⟨%γ1, %id1, %Hok1, #H1, #T1, Hl⟩
  icases isNode_id_agree γ1 γn id1 γn.id n.loc $$ H1 Hnode with %Hid1
  subst Hid1
  ihave %Hg1 := EtcdGrove.isNode_id γ1 γn.id n.loc $$ H1
  have Hr1 : γ1.raft = γ.raft := Hok1.1.1
  ihave %Hcn := nodeTabOk_agree γ n γ1 γn $$ T1 Htab
  have Hgen : γ1.gen = γn.gen := by
    simp only [cfgNamesOf, Prod.mk.injEq] at Hcn
    exact Hcn.2.2.2.2.2.2.2.2.2.2.1
  iunfold EtcdGrove.nodeLiveRaw at Hl
  icases Hl with ⟨Hlv, Hsl⟩
  ihave Hsl : genView γ.raft γn.id γ1.cx q.half γn.gen $$ [Hsl]
  · rw [← Hr1, ← Hg1, ← Hgen]; iexact Hsl
  have HrE : (↑(raftN γ.raft) : CoPset) ⊆ E := by
    intro p hp
    unfold raftN at hp; rw [HNs] at hp
    exact HE p (nclose_subseteq N "raft" p hp)
  ihave Hpend : pendBatchAtE γ.raft γn.id γn.gen nb st'.durable W E0 $$ [Hpend]
  · rw [← Hnok.1]; iexact Hpend
  ihave #Hhd' : slotHeadW γ.raft γn.id γn.gen nb $$ []
  · rw [← Hnok.1]; iexact Hhd
  ihave ⟨%Hwtv, Hb⟩ : iprop(⌜wp.tv = false⌝ ∗
      (⌜st.cutState st' wp = st.durable⌝ ∨ durPers γ.raft γn.id st.durable E0)) $$ [Hbase]
  · icases Hbase with (%Hw | ⟨%Hcw, #Hd⟩)
    · isplitr; · ipureintro; rw [Hw]; rfl
      ileft; ipureintro; rw [Hw]; exact NodeDriverState.cutState_init st st'
    · isplitr; · ipureintro; exact Hcw.elim (·.1) (·.1)
      iright; rw [← Hnok.1]; iexact Hd
  -- (2026-12-01, #66 T3b) the batch's bounds and the drop witness the `Ready` handed out
  ihave #Hdr := lagWitD_drop γn.raft γn.id st.durable st'.hardState.Term' (L.map (·.snap)) es $$ Hlw
  iunfold dropRdy at Hdr
  icases Hdr with ⟨%Hbnd, #Hdh⟩
  ihave #Hdw : □ (⌜DropHeld st.durable (L.map (·.snap)) es⌝ -∗
      dropHeldW γ.raft γn.id st.durable st'.hardState.Term' (L.map (·.snap)) es) $$ []
  · rw [← Hnok.1]; iexact Hdh
  imod raft_cutQB E γ.raft γn.id (st.cutState st' wp) st.durable γ1.cx q.half γn.gen nb st'.durable W E0
      st'.hardState.Commit' st'.hardState.Term' (L.map (·.snap)) es wp'.k HrE HS' Hcut Hbnd
    $$ Hnc Hdg Hsl Hpend Hhd' Hb Hdw with ⟨Hnc, Hdg, Hsl, Hpend, #Hd0⟩
  imodintro
  iframe Hnc
  isplitl [Hbusy Hgv Hd1 Hd2 Hbw Hpend Htl]
  · iexists γn, ds', es, L, W, E0, nb
    isplitr
    · ipureintro; exact ⟨rfl, Hnok, HU, HNs, Hγs, Hds, Hdyn, Hh, HS, Hdtv⟩
    iframe Hci Hpool Hlb Hhc Htab Hkey Hnode Hbusy Hgv Hd1 Hd2 Hbw Hhd Htl HtS Hmw Htl' Hlw
    isplitl [Hpend]
    · rw [Hnok.1]; iexact Hpend
    iright
    isplitr
    · ipureintro; exact Or.inl Hc'
    rw [Hnok.1]; iexact Hd0
  isplitl [Hdg]
  · unfold raftStateU
    have Hterm : (st.durable.cutAt (L.map (·.snap)) es wp'.k).term = (st.cutState st' wp).term := by
      rw [← Hst', NodeDriverState.cutState_term _ _ _ ⟨Hc'.2.1, Hc'.2.2.1⟩ Hc'.1,
        NodeDriverState.cutState_term _ _ _ ⟨Hc'.2.1, Hc'.2.2.1⟩ Hwtv]
    rw [Hst', Hterm]
    iframe Hdg Hbi HtS0
  unfold nodeRunning
  iexists γ1, γn.id
  iframe H1 T1
  isplitr
  · ipureintro; exact Hok1
  unfold EtcdGrove.nodeLiveRaw
  iframe Hlv
  rw [Hr1, Hg1, Hgen]
  iexact Hsl

/-- (#66 landing point A) **The cut law at a crash** (the API's `readyEnterAt_crashCut`): after the
crash of the generation, the arm's token moves the durable state to the cut at `wp'` (what the
storage kept) and gives the vacancy back, the batch dead with its generation (`raft_crash_cutQ`,
`raft_crash`). -/
theorem readyEnterAtI_crashCut (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64)
    (st st' : NodeDriverState) (ms : List QMsg) (wp wp' : WritePt) (E : CoPset) (x : CrashNames)
    (q : Qp) :
    ↑N ⊆ E → st.CutOkAt st' wp' → wp.le wp' →
    ⊢ crashed -∗ nodeCrashTokU (GF := GF) γ id x -∗ nodeArmU n γ x -∗ nodeRunning n γ N q -∗
      readyEnterAtI n γ N id st st' ms wp -∗ raftStateU γ id (st.cutState st' wp) ={E}=∗
      raftStateU γ id (st.cutState st' wp') ∗ nodeVacantU γ id := by
  intro HE Hc' _
  unfold readyEnterAtI
  iintro #Hc Htok #Harm Hrun ⟨%γn, %ds', %es, %L, %W, %E0, %nb, %Hp, #Hci, #Hpool, #Hlb, #Hhc, #Htab,
    #Hkey, #Hnode, -, -, -, -, -, Hpend, #Hhd, -, #HtS, -, -, #Hlw, Hbase⟩ Hrs
  obtain ⟨Hid, Hnok, HU, HNs, Hγs, Hds, Hdyn, Hh, HS, Hdtv⟩ := Hp
  subst Hid
  obtain ⟨Hst', HS', Hcut⟩ := cutOkAt_states st st' wp' es L Hh HS Hc'
  iunfold raftStateU at Hrs
  icases Hrs with ⟨Hdg, #HtS0, #Hbi⟩
  iunfold nodeRunning at Hrun
  icases Hrun with ⟨%γ1, %id1, %Hok1, #H1, #T1, Hl⟩
  icases isNode_id_agree γ1 γn id1 γn.id n.loc $$ H1 Hnode with %Hid1
  subst Hid1
  ihave %Hg1 := EtcdGrove.isNode_id γ1 γn.id n.loc $$ H1
  have Hr1 : γ1.raft = γ.raft := Hok1.1.1
  ihave %Hcn := nodeTabOk_agree γ n γ1 γn $$ T1 Htab
  have Hgen : γ1.gen = γn.gen := by
    simp only [cfgNamesOf, Prod.mk.injEq] at Hcn
    exact Hcn.2.2.2.2.2.2.2.2.2.2.1
  ihave %Hx := nodeArmU_agree n γ x γ1.cx $$ Harm []
  · unfold nodeArmU; iexists γ1; iframe T1; ipureintro; rfl
  subst Hx
  iunfold EtcdGrove.nodeLiveRaw at Hl
  icases Hl with ⟨-, Hsl⟩
  ihave Hsl : genView γ.raft γn.id γ1.cx q.half γn.gen $$ [Hsl]
  · rw [← Hr1, ← Hg1, ← Hgen]; iexact Hsl
  have HrE : (↑(raftN γ.raft) : CoPset) ⊆ E := by
    intro p hp
    unfold raftN at hp; rw [HNs] at hp
    exact HE p (nclose_subseteq N "raft" p hp)
  ihave Hpend : pendBatchAtE γ.raft γn.id γn.gen nb st'.durable W E0 $$ [Hpend]
  · rw [← Hnok.1]; iexact Hpend
  ihave #Hhd' : slotHeadW γ.raft γn.id γn.gen nb $$ []
  · rw [← Hnok.1]; iexact Hhd
  ihave ⟨%Hwtv, Hb⟩ : iprop(⌜wp.tv = false⌝ ∗
      (⌜st.cutState st' wp = st.durable⌝ ∨ durPers γ.raft γn.id st.durable E0)) $$ [Hbase]
  · icases Hbase with (%Hw | ⟨%Hcw, #Hd⟩)
    · isplitr; · ipureintro; rw [Hw]; rfl
      ileft; ipureintro; rw [Hw]; exact NodeDriverState.cutState_init st st'
    · isplitr; · ipureintro; exact Hcw.elim (·.1) (·.1)
      iright; rw [← Hnok.1]; iexact Hd
  iunfold nodeCrashTokU at Htok
  -- (2026-12-01, #66 T3b) the batch's bounds and the drop witness the `Ready` handed out
  ihave #Hdr := lagWitD_drop γn.raft γn.id st.durable st'.hardState.Term' (L.map (·.snap)) es $$ Hlw
  iunfold dropRdy at Hdr
  icases Hdr with ⟨%Hbnd, #Hdh⟩
  ihave #Hdw : □ (⌜DropHeld st.durable (L.map (·.snap)) es⌝ -∗
      dropHeldW γ.raft γn.id st.durable st'.hardState.Term' (L.map (·.snap)) es) $$ []
  · rw [← Hnok.1]; iexact Hdh
  imod raft_crash_cutQB E γ.raft γn.id (st.cutState st' wp) st.durable γ1.cx q.half γn.gen nb
      st'.durable W E0 st'.hardState.Commit' st'.hardState.Term' (L.map (·.snap)) es wp'.k HrE HS' Hcut Hbnd
    $$ Hc Htok Hdg Hsl Hpend Hhd' Hb Hdw with ⟨Htok, Hdg, -⟩
  imod raft_crash E γ.raft γn.id γ1.cx HrE $$ Hc Htok with Hslot
  imodintro
  isplitl [Hdg]
  · unfold raftStateU
    have Hterm : (st.durable.cutAt (L.map (·.snap)) es wp'.k).term = (st.cutState st' wp).term := by
      rw [← Hst', NodeDriverState.cutState_term _ _ _ ⟨Hc'.2.1, Hc'.2.2.1⟩ Hc'.1,
        NodeDriverState.cutState_term _ _ _ ⟨Hc'.2.1, Hc'.2.2.1⟩ Hwtv]
    rw [Hst', Hterm]
    iframe Hdg Hbi HtS0
  unfold nodeVacantU; iexact Hslot

/-- (2026-11-30, S0) A crash point that writes the term and vote: its state and the batch's. -/
theorem crashOkTV_states (st st' : NodeDriverState) (wp : WritePt) (es : List EntryM)
    (L : Option SnapLoan) (Hh : st'.handling = some (es, L))
    (HS : st'.durable = readyDurable st.durable st'.hardState L es) (Hc : st.CrashOkTV st' wp) :
    st.cutState st' wp = st.durable.cutAtTV st'.hardState.Term' st'.hardState.Vote'
      (if wp.snap then L.map (·.snap) else none) es wp.k ∧
    st'.durable = st.durable.next st'.hardState.Term' st'.hardState.Vote' st'.hardState.Commit'
      (L.map (·.snap)) es ∧
    (wp.k = 0 ∨ wp.k < es.length) ∧
    ((if wp.snap then L.map (·.snap) else none) = L.map (·.snap) ∨
      ((if wp.snap then L.map (·.snap) else none) = none ∧ wp.k = 0)) := by
  obtain ⟨Htv, es', L', Hh', Hsn, Hcut⟩ := Hc
  rw [Hh] at Hh'
  cases Hh'
  refine ⟨?_, by rw [HS]; rfl, Hcut, ?_⟩
  · unfold NodeDriverState.cutState
    rw [Hh]
    simp only [Htv, ↓reduceIte]
  · rcases Hsn with h | ⟨h1, h2⟩
    · left
      cases L with
      | none => simp
      | some l => simp only [Option.isSome_some] at h; simp [h]
    · right; simp [h1, h2]

/-- (2026-11-30, S0) **The cut law at a crash, at a point that writes the term and vote** (the API's
`readyEnterAt_crashTV`): after the crash of the generation, the arm's token moves the durable state to
the cut at `wp'` (the `Ready`'s term and vote, its vote pending: `raft_crash_cutQTV`), the vacancy comes
back (`raft_crash`) and enters the pending vote (`raft_vacant_mint`). -/
theorem readyEnterAtI_crashTV (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64)
    (st st' : NodeDriverState) (ms : List QMsg) (wp wp' : WritePt) (E : CoPset) (x : CrashNames)
    (q : Qp) :
    ↑N ⊆ E → st.CrashOkTV st' wp' → wp.le wp' →
    ⊢ crashed -∗ nodeCrashTokU (GF := GF) γ id x -∗ nodeArmU n γ x -∗ nodeRunning n γ N q -∗
      readyEnterAtI n γ N id st st' ms wp -∗ raftStateU γ id (st.cutState st' wp) ={E}=∗
      raftStateU γ id (st.cutState st' wp') ∗ nodeVacantU γ id := by
  intro HE Hc' _
  unfold readyEnterAtI
  iintro #Hc Htok #Harm Hrun ⟨%γn, %ds', %es, %L, %W, %E0, %nb, %Hp, #Hci, #Hpool, #Hlb, #Hhc, #Htab,
    #Hkey, #Hnode, -, -, -, -, -, Hpend, #Hhd, -, #HtS, -, -, #Hlw, Hbase⟩ Hrs
  obtain ⟨Hid, Hnok, HU, HNs, Hγs, Hds, Hdyn, Hh, HS, Hdtv⟩ := Hp
  subst Hid
  obtain ⟨Hst', HS', Hcut, Hsn'⟩ := crashOkTV_states st st' wp' es L Hh HS Hc'
  iunfold raftStateU at Hrs
  icases Hrs with ⟨Hdg, #HtS0, #Hbi⟩
  iunfold nodeRunning at Hrun
  icases Hrun with ⟨%γ1, %id1, %Hok1, #H1, #T1, Hl⟩
  icases isNode_id_agree γ1 γn id1 γn.id n.loc $$ H1 Hnode with %Hid1
  subst Hid1
  ihave %Hg1 := EtcdGrove.isNode_id γ1 γn.id n.loc $$ H1
  have Hr1 : γ1.raft = γ.raft := Hok1.1.1
  ihave %Hcn := nodeTabOk_agree γ n γ1 γn $$ T1 Htab
  have Hgen : γ1.gen = γn.gen := by
    simp only [cfgNamesOf, Prod.mk.injEq] at Hcn
    exact Hcn.2.2.2.2.2.2.2.2.2.2.1
  ihave %Hx := nodeArmU_agree n γ x γ1.cx $$ Harm []
  · unfold nodeArmU; iexists γ1; iframe T1; ipureintro; rfl
  subst Hx
  iunfold EtcdGrove.nodeLiveRaw at Hl
  icases Hl with ⟨-, Hsl⟩
  ihave Hsl : genView γ.raft γn.id γ1.cx q.half γn.gen $$ [Hsl]
  · rw [← Hr1, ← Hg1, ← Hgen]; iexact Hsl
  have HrE : (↑(raftN γ.raft) : CoPset) ⊆ E := by
    intro p hp
    unfold raftN at hp; rw [HNs] at hp
    exact HE p (nclose_subseteq N "raft" p hp)
  ihave Hpend : pendBatchAtE γ.raft γn.id γn.gen nb st'.durable W E0 $$ [Hpend]
  · rw [← Hnok.1]; iexact Hpend
  ihave #Hhd' : slotHeadW γ.raft γn.id γn.gen nb $$ []
  · rw [← Hnok.1]; iexact Hhd
  ihave ⟨%Hwtv, Hb⟩ : iprop(⌜wp.tv = false⌝ ∗
      (⌜st.cutState st' wp = st.durable⌝ ∨ durPers γ.raft γn.id st.durable E0)) $$ [Hbase]
  · icases Hbase with (%Hw | ⟨%Hcw, #Hd⟩)
    · isplitr; · ipureintro; rw [Hw]; rfl
      ileft; ipureintro; rw [Hw]; exact NodeDriverState.cutState_init st st'
    · isplitr; · ipureintro; exact Hcw.elim (·.1) (·.1)
      iright; rw [← Hnok.1]; iexact Hd
  iunfold nodeCrashTokU at Htok
  -- (2026-12-01, #66 T3, helper tv) the batch's bounds and the drop witness the `Ready` handed out
  ihave #Hdr := lagWitD_drop γn.raft γn.id st.durable st'.hardState.Term' (L.map (·.snap)) es $$ Hlw
  iunfold dropRdy at Hdr
  icases Hdr with ⟨%Hbnd, #Hdh⟩
  ihave #Hdw : □ (⌜DropHeld st.durable (L.map (·.snap)) es⌝ -∗
      dropHeldW γ.raft γn.id st.durable st'.hardState.Term' (L.map (·.snap)) es) $$ []
  · rw [← Hnok.1]; iexact Hdh
  imod raft_crash_cutQTVB E γ.raft γn.id (st.cutState st' wp) st.durable γ1.cx q.half γn.gen nb
      st'.durable W E0 st'.hardState.Commit' st'.hardState.Term' (L.map (·.snap)) es wp'.k
      st'.hardState.Term' st'.hardState.Vote' _ HrE HS' Hdtv.1 Hcut Hbnd Hsn'
    $$ Hc Htok Hdg Hsl Hpend Hhd' Hb Hdw with ⟨Htok, Hdg, -⟩
  imod raft_crash E γ.raft γn.id γ1.cx HrE $$ Hc Htok with Hslot
  imod raft_vacant_mint E γ.raft γn.id _ HrE $$ Hslot Hdg with ⟨Hslot, Hdg⟩
  imodintro
  isplitl [Hdg]
  · unfold raftStateU
    have Hterm : (st.durable.cutAtTV st'.hardState.Term' st'.hardState.Vote'
        (if wp'.snap then L.map (·.snap) else none) es wp'.k).term = st'.durable.term := by
      rw [HS]; rfl
    rw [Hst', Hterm, ← Hnok.2.1]
    iframe Hdg Hbi HtS
  unfold nodeVacantU; iexact Hslot

/-- (2026-12-01, #66 tier 2, T2 stage 3) A lag cut point's state and the batch's, by `CutOkLag`. -/
theorem cutOkLag_states (st st' : NodeDriverState) (wp : WritePt) (es : List EntryM)
    (L : Option SnapLoan) (Hh : st'.handling = some (es, L))
    (HS : st'.durable = readyDurable st.durable st'.hardState L es) (Hc : st.CutOkLag st' wp) :
    st.cutState st' wp = st.durable.cutLag (L.map (·.snap)) es wp.k ∧
    st'.durable = st.durable.next st'.hardState.Term' st'.hardState.Vote' st'.hardState.Commit'
      (L.map (·.snap)) es ∧
    wp.k ≤ es.length ∧ ((L.map (·.snap)).isSome ∨ 0 < wp.k) := by
  refine ⟨NodeDriverState.cutState_lag st st' wp es L Hh Hc, by rw [HS]; rfl, ?_⟩
  obtain ⟨-, -, es', L', Hh', -, Hk, Hkl⟩ := Hc
  rw [Hh] at Hh'
  cases Hh'
  refine ⟨Hkl, ?_⟩
  cases L with
  | none => right; simpa using Hk
  | some _ => left; rfl

/-- (2026-12-01, T2 stage 3) The durable state at a point the batch's `readyEnterAtI` records (the
batch's start, or a cut of it): the state before the batch, or a cut of it with the invariants of
the state before the batch. -/
theorem readyEnterAtI_base (γn : NodeNames) (st st' : NodeDriverState) (wp : WritePt) (E0 : DurMaps) :
    (⌜wp = WritePt.init⌝ ∨ ⌜st.CutOkAt st' wp ∨ st.CutOkLag st' wp⌝ ∗
        durPers (GF := GF) γn.raft γn.id st.durable E0) ⊢
      ⌜st.cutState st' wp = st.durable⌝ ∨ durPers γn.raft γn.id st.durable E0 := by
  iintro Hbase
  icases Hbase with (%Hw | ⟨-, #Hd⟩)
  · ileft; ipureintro; rw [Hw]; exact NodeDriverState.cutState_init st st'
  · iright; iexact Hd

/-- (2026-12-01, #66 tier 2, T2 stage 3) **The lag cut law** (the API's `readyEnterAt_cutLag`): at a
durable write of a `Ready` that changes the term or the vote, that writes neither (`CutOkLag`), the
durable state moves from the state at `wp` to the lag cut at `wp'` (`raft_cutQLag`), the batch
staying queued, with the witness the `Ready` handed out (`lagWit_cutWitM`, in a cluster without a
bootstrap log). -/
theorem readyEnterAtI_cutLag (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64)
    (st st' : NodeDriverState) (ms : List QMsg) (wp wp' : WritePt) (E : CoPset) (q : Qp) :
    ↑N ⊆ E → γ.raft.reBoot = [] → st.CutOkLag st' wp' → wp.le wp' →
    ⊢ readyEnterAtI (GF := GF) n γ N id st st' ms wp -∗ notCrashed -∗
      raftStateU γ id (st.cutState st' wp) ∗ nodeRunning n γ N q ={E}=∗
      notCrashed ∗ readyEnterAtI n γ N id st st' ms wp' ∗
        raftStateU γ id (st.cutState st' wp') ∗ nodeRunning n γ N q := by
  intro HE Hb Hc' _
  unfold readyEnterAtI
  iintro ⟨%γn, %ds', %es, %L, %W, %E0, %nb, %Hp, #Hci, #Hpool, #Hlb, #Hhc, #Htab, #Hkey, #Hnode,
    Hbusy, Hgv, Hd1, Hd2, Hbw, Hpend, #Hhd, Htl, #HtS, #Hmw, #Htl', #Hlw, Hbase⟩ Hnc ⟨Hrs, Hrun⟩
  obtain ⟨Hid, Hnok, HU, HNs, Hγs, Hds, Hdyn, Hh, HS, Hdtv⟩ := Hp
  subst Hid
  obtain ⟨Hst', HS', Hcut, Hk⟩ := cutOkLag_states st st' wp' es L Hh HS Hc'
  iunfold raftStateU at Hrs
  icases Hrs with ⟨Hdg, #HtS0, #Hbi⟩
  iunfold nodeRunning at Hrun
  icases Hrun with ⟨%γ1, %id1, %Hok1, #H1, #T1, Hl⟩
  icases isNode_id_agree γ1 γn id1 γn.id n.loc $$ H1 Hnode with %Hid1
  subst Hid1
  ihave %Hg1 := EtcdGrove.isNode_id γ1 γn.id n.loc $$ H1
  have Hr1 : γ1.raft = γ.raft := Hok1.1.1
  ihave %Hcn := nodeTabOk_agree γ n γ1 γn $$ T1 Htab
  have Hgen : γ1.gen = γn.gen := by
    simp only [cfgNamesOf, Prod.mk.injEq] at Hcn
    exact Hcn.2.2.2.2.2.2.2.2.2.2.1
  iunfold EtcdGrove.nodeLiveRaw at Hl
  icases Hl with ⟨Hlv, Hsl⟩
  ihave Hsl : genView γ.raft γn.id γ1.cx q.half γn.gen $$ [Hsl]
  · rw [← Hr1, ← Hg1, ← Hgen]; iexact Hsl
  have HrE : (↑(raftN γ.raft) : CoPset) ⊆ E := by
    intro p hp
    unfold raftN at hp; rw [HNs] at hp
    exact HE p (nclose_subseteq N "raft" p hp)
  ihave Hpend : pendBatchAtE γ.raft γn.id γn.gen nb st'.durable W E0 $$ [Hpend]
  · rw [← Hnok.1]; iexact Hpend
  ihave #Hhd' : slotHeadW γ.raft γn.id γn.gen nb $$ []
  · rw [← Hnok.1]; iexact Hhd
  ihave #Hbase' := readyEnterAtI_base γn st st' wp E0 $$ Hbase
  ihave Hb0 : iprop(⌜st.cutState st' wp = st.durable⌝ ∨ durPers γ.raft γn.id st.durable E0)
    $$ [Hbase']
  · rw [← Hnok.1]; iexact Hbase'
  -- (2026-12-01, #66 T3b) the lag cut's witness and the drop witness the `Ready` handed out
  ihave #Hlw0 : lagWit γ.raft γn.id st.durable (L.map (·.snap)) es $$ []
  · rw [← Hnok.1]; iapply lagWitD_lag $$ Hlw
  ihave #Hdr := lagWitD_drop γn.raft γn.id st.durable st'.hardState.Term' (L.map (·.snap)) es $$ Hlw
  iunfold dropRdy at Hdr
  icases Hdr with ⟨%Hbnd, #Hdh⟩
  ihave #Hdh' : □ (⌜DropHeld st.durable (L.map (·.snap)) es⌝ -∗
      dropHeldW γ.raft γn.id st.durable st'.hardState.Term' (L.map (·.snap)) es) $$ []
  · rw [← Hnok.1]; iexact Hdh
  imod raft_cutQLagB E γ.raft γn.id (st.cutState st' wp) st.durable γ1.cx q.half γn.gen nb
      st'.durable W E0 st'.hardState.Term' st'.hardState.Term' st'.hardState.Vote' st'.hardState.Commit'
      (L.map (·.snap)) es wp'.k HrE Hb HS' Hcut Hk Hbnd
    $$ Hnc Hdg Hsl Hpend Hhd' Hb0 Hlw0 Hdh' with ⟨Hnc, Hdg, Hsl, Hpend, #Hd0, %Htm⟩
  imodintro
  iframe Hnc
  isplitl [Hbusy Hgv Hd1 Hd2 Hbw Hpend Htl]
  · iexists γn, ds', es, L, W, E0, nb
    isplitr
    · ipureintro; exact ⟨rfl, Hnok, HU, HNs, Hγs, Hds, Hdyn, Hh, HS, Hdtv⟩
    iframe Hci Hpool Hlb Hhc Htab Hkey Hnode Hbusy Hgv Hd1 Hd2 Hbw Hhd Htl HtS Hmw Htl' Hlw
    isplitl [Hpend]
    · rw [Hnok.1]; iexact Hpend
    iright
    isplitr
    · ipureintro; exact Or.inr Hc'
    rw [Hnok.1]; iexact Hd0
  isplitl [Hdg]
  · unfold raftStateU
    rw [Hst']
    have h1 : uint.Z (st.durable.cutLag (L.map (·.snap)) es wp'.k).term ≤
        uint.Z st'.durable.term := by
      rw [HS']; exact Htm Hdtv.1.1
    iframe Hdg Hbi
    rw [← Hnok.2.1]
    iapply termLB_le γn.bud st'.durable.term _ h1 $$ HtS
  unfold nodeRunning
  iexists γ1, γn.id
  iframe H1 T1
  isplitr
  · ipureintro; exact Hok1
  unfold EtcdGrove.nodeLiveRaw
  iframe Hlv
  rw [Hr1, Hg1, Hgen]
  iexact Hsl

/-- (2026-12-01, #66 tier 2, T2 stage 3) **The lag cut law at a crash** (the API's
`readyEnterAt_crashCutLag`): after the crash of the generation, the arm's token moves the durable
state to the lag cut at `wp'` (what the storage kept, as raft restarts it: `raft_crash_cutQLag`) and
gives the vacancy back (`raft_crash`), the batch dead with its generation. -/
theorem readyEnterAtI_crashCutLag (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64)
    (st st' : NodeDriverState) (ms : List QMsg) (wp wp' : WritePt) (E : CoPset) (x : CrashNames)
    (q : Qp) :
    ↑N ⊆ E → γ.raft.reBoot = [] → st.CutOkLag st' wp' → wp.le wp' →
    ⊢ crashed -∗ nodeCrashTokU (GF := GF) γ id x -∗ nodeArmU n γ x -∗ nodeRunning n γ N q -∗
      readyEnterAtI n γ N id st st' ms wp -∗ raftStateU γ id (st.cutState st' wp) ={E}=∗
      raftStateU γ id (st.cutState st' wp') ∗ nodeVacantU γ id := by
  intro HE Hb Hc' _
  unfold readyEnterAtI
  iintro #Hc Htok #Harm Hrun ⟨%γn, %ds', %es, %L, %W, %E0, %nb, %Hp, #Hci, #Hpool, #Hlb, #Hhc, #Htab,
    #Hkey, #Hnode, -, -, -, -, -, Hpend, #Hhd, -, #HtS, -, -, #Hlw, Hbase⟩ Hrs
  obtain ⟨Hid, Hnok, HU, HNs, Hγs, Hds, Hdyn, Hh, HS, Hdtv⟩ := Hp
  subst Hid
  obtain ⟨Hst', HS', Hcut, Hk⟩ := cutOkLag_states st st' wp' es L Hh HS Hc'
  iunfold raftStateU at Hrs
  icases Hrs with ⟨Hdg, #HtS0, #Hbi⟩
  iunfold nodeRunning at Hrun
  icases Hrun with ⟨%γ1, %id1, %Hok1, #H1, #T1, Hl⟩
  icases isNode_id_agree γ1 γn id1 γn.id n.loc $$ H1 Hnode with %Hid1
  subst Hid1
  ihave %Hg1 := EtcdGrove.isNode_id γ1 γn.id n.loc $$ H1
  have Hr1 : γ1.raft = γ.raft := Hok1.1.1
  ihave %Hcn := nodeTabOk_agree γ n γ1 γn $$ T1 Htab
  have Hgen : γ1.gen = γn.gen := by
    simp only [cfgNamesOf, Prod.mk.injEq] at Hcn
    exact Hcn.2.2.2.2.2.2.2.2.2.2.1
  ihave %Hx := nodeArmU_agree n γ x γ1.cx $$ Harm []
  · unfold nodeArmU; iexists γ1; iframe T1; ipureintro; rfl
  subst Hx
  iunfold EtcdGrove.nodeLiveRaw at Hl
  icases Hl with ⟨-, Hsl⟩
  ihave Hsl : genView γ.raft γn.id γ1.cx q.half γn.gen $$ [Hsl]
  · rw [← Hr1, ← Hg1, ← Hgen]; iexact Hsl
  have HrE : (↑(raftN γ.raft) : CoPset) ⊆ E := by
    intro p hp
    unfold raftN at hp; rw [HNs] at hp
    exact HE p (nclose_subseteq N "raft" p hp)
  ihave Hpend : pendBatchAtE γ.raft γn.id γn.gen nb st'.durable W E0 $$ [Hpend]
  · rw [← Hnok.1]; iexact Hpend
  ihave #Hhd' : slotHeadW γ.raft γn.id γn.gen nb $$ []
  · rw [← Hnok.1]; iexact Hhd
  ihave #Hbase' := readyEnterAtI_base γn st st' wp E0 $$ Hbase
  ihave Hb0 : iprop(⌜st.cutState st' wp = st.durable⌝ ∨ durPers γ.raft γn.id st.durable E0)
    $$ [Hbase']
  · rw [← Hnok.1]; iexact Hbase'
  -- (2026-12-01, #66 T3b) the lag cut's witness and the drop witness the `Ready` handed out
  ihave #Hlw0 : lagWit γ.raft γn.id st.durable (L.map (·.snap)) es $$ []
  · rw [← Hnok.1]; iapply lagWitD_lag $$ Hlw
  ihave #Hdr := lagWitD_drop γn.raft γn.id st.durable st'.hardState.Term' (L.map (·.snap)) es $$ Hlw
  iunfold dropRdy at Hdr
  icases Hdr with ⟨%Hbnd, #Hdh⟩
  ihave #Hdh' : □ (⌜DropHeld st.durable (L.map (·.snap)) es⌝ -∗
      dropHeldW γ.raft γn.id st.durable st'.hardState.Term' (L.map (·.snap)) es) $$ []
  · rw [← Hnok.1]; iexact Hdh
  iunfold nodeCrashTokU at Htok
  imod raft_crash_cutQLagB E γ.raft γn.id (st.cutState st' wp) st.durable γ1.cx q.half γn.gen nb
      st'.durable W E0 st'.hardState.Term' st'.hardState.Term' st'.hardState.Vote' st'.hardState.Commit'
      (L.map (·.snap)) es wp'.k HrE Hb HS' Hcut Hk Hbnd
    $$ Hc Htok Hdg Hsl Hpend Hhd' Hb0 Hlw0 Hdh' with ⟨Htok, Hdg, -, %Htm⟩
  imod raft_crash E γ.raft γn.id γ1.cx HrE $$ Hc Htok with Hslot
  imodintro
  isplitl [Hdg]
  · unfold raftStateU
    rw [Hst']
    have h1 : uint.Z (st.durable.cutLag (L.map (·.snap)) es wp'.k).term ≤
        uint.Z st'.durable.term := by
      rw [HS']; exact Htm Hdtv.1.1
    iframe Hdg Hbi
    rw [← Hnok.2.1]
    iapply termLB_le γn.bud st'.durable.term _ h1 $$ HtS
  unfold nodeVacantU; iexact Hslot

end nodeHeap2839

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
/-- (2026-11-01, durability stage II (m)) `ReadyRestFacts` of a `Ready` without a snapshot, from
raft's `ReadyFacts` at the cut. -/
theorem readyRestFacts_of_none (st : NodeDriverState) (ds ce es : List EntryM) (h p' : HardStateM)
    (Hp' : p' = phsNext st.hardState h) (Hlen : st.delivered.length = ds.length)
    (Hce : LogEntry.toEntries (strip ce) st.delivered.length = ce)
    (Hrf : ReadyFacts st.durable st.hardState p' ds ce es none) :
    ReadyRestFacts st (strip ce) es h none := by
  subst Hp'
  obtain ⟨g20, g4, g8, g9, g10, g14, g17⟩ := Hrf
  have u1 := uint_nat_eq st.hardState.Commit'
  have u2 := uint_nat_eq (phsNext st.hardState h).Commit'
  refine ⟨by omega, g8, g9, ?_, fun j e hj hb => ?_, fun e0 he0 => ?_, g20⟩
  · simp only [List.length_append, strip_length] at g10 ⊢; omega
  · have hj' : ce[j]? = some (e.toEntryM (W64 (st.delivered.length + j + 1))) := by
      rw [← Hce]; unfold LogEntry.toEntries; rw [List.getElem?_mapIdx, hj]; rfl
    have := g14 j _ hj' (by rw [← Hlen]; exact hb)
    rw [← Hlen] at this
    rw [this, show ((st.delivered.length : Int) + (j : Int) + 1) =
      (st.delivered.length : Int) + 1 + (j : Int) by omega]
  · have := g17 e0 he0
    have := uint_nat_eq e0.Index'
    omega

/-- (2026-11-01, durability stage II (m)) `ReadyRestFacts` of a `Ready` with a snapshot. -/
theorem readyRestFacts_of_some (st : NodeDriverState) (ds es : List EntryM) (h p' : HardStateM)
    (l : SnapLoan) (Hp' : p' = phsNext st.hardState h)
    (Hrf : ReadyFacts st.durable st.hardState p' ds [] es (some l)) :
    ReadyRestFacts st [] es h (some l) := by
  subst Hp'
  obtain ⟨g20, g4, g8, g7a, g7b⟩ := Hrf
  have u1 := uint_nat_eq st.hardState.Commit'
  have u2 := uint_nat_eq (phsNext st.hardState h).Commit'
  have u3 := uint_nat_eq l.snap.Metadata'.Index'
  exact ⟨by omega, g8, by omega, by omega, g20⟩


end node

section nodeHeap2977
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (2026-11-29) **A cut batch's durable log is committed through its commit index**: its
`batchOk`'s `durPers`, read off the queued batch before it is entered. -/
theorem pendBatch_committed (γ : RaftNames) (id : w64) (g : Nat) (S' : RaftState) (W : DurMaps) :
    pendBatch (GF := GF) γ id g S' W ⊢ pendBatch γ id g S' W ∗ ∃ fp : List EntryM,
      ⌜FullOk S'.base fp ∧ uint.nat S'.commit ≤ (fp ++ S'.ents).length⌝ ∗
      isCommitted γ ((fp ++ S'.ents).take (uint.nat S'.commit)) := by
  refine (persistent_entails_left ?_).trans .rfl
  unfold pendBatch pendBatchAt batchOk
  iintro ⟨%n, ⟨%γs, %E, -, -, %π, -, -, Hd⟩, -, -⟩
  iunfold durPers at Hd
  icases Hd with ⟨%kd, %fp, %hf, -, -, -, -, -, -, -, -, #Hcommit, -⟩
  obtain ⟨-, -, -, -, hfull, -, -, -, hmax⟩ := hf
  have hc : (uint.Z S'.commit).toNat = uint.nat S'.commit := by word
  isimp only [hc] at Hcommit
  iexists fp
  iframe Hcommit
  ipureintro
  refine ⟨hfull, ?_⟩
  have hlen := hfull.1
  unfold plogLastIndexZ at hmax
  simp only at hmax hlen
  simp only [List.length_append]
  have := uint_nat_eq S'.commit
  omega

/-- **Receiving a `Ready`, opened**: the node's raft channel and driver token, and the update
from what raft's receive gives to `readyPost`. -/
theorem readyRecv_open (n : NodeH) (ch : Loc) (γ : Cluster) (N : Namespace) (id0 : w64)
    (st : NodeDriverState) (Hh : st.handling = none) :
    ⊢ isReadyChan (GF := GF) n γ N ch -∗ isNode n γ N id0 -∗ nodeDriver n γ N st -∗
      ∃ (γn : NodeNames) (id : w64) (ds : List EntryM),
        EtcdGrove.isReadyChanRaw γn ch ∗ EtcdGrove.nodeDriverChan γn id n.loc ds st.hardState ∗
        (∀ rd : Ready, (∃ (ce es : List EntryM) (ms : List QMsg) (p' : HardStateM)
            (L : Option SnapLoan), readyDataL γn rd ds ce es ms st.hardState p' L ∗
            nodeDriverBusy γn id n.loc (dlvAfter ds ce L) es p' L ∗
            readyCut γn rd ds ce es ms st.hardState p' L ∗
            gateTr γn.raft.reTrace (rtkElem γn.esc ms)) ={⊤}=∗
          readyPostT n γ N id0 st rd) := by
  iintro #Hrc #Hnode0 Hdrv
  iunfold nodeDriver at Hdrv
  icases Hdrv with ⟨%γn, %id, %ds, %Hf, #Hci, #Hlb0, %Hdyn, #Htab, #Hhc0, #Hkey, Htok⟩
  obtain ⟨Hnok, Hγs, Hds⟩ := Hf
  have Hγr := Hnok.1
  have Hγb := Hnok.2.1
  ihave ⟨#Hpool, %HU⟩ : rdPool γ N ∗ ⌜UniNames γ N⌝ $$ []
  · iunfold isNode at Hnode0
    icases Hnode0 with ⟨%γn0, -, -, -, -, #Hp, %Hu⟩
    iframe Hp; ipureintro; exact Hu
  ihave %HNs : ⌜γ.raft.reNs = N .@ "raft"⌝ $$ []
  · iunfold clusterInv at Hci
    icases Hci with ⟨%H, -⟩
    ipureintro; exact H
  icases Htok with (⟨-, Htok, Hdur⟩ | ⟨%es0, %L0, %W0, %Hh', -⟩)
  rotate_left
  · rw [Hh] at Hh'; cases Hh'
  ihave ⟨Htok, #Hnode⟩ := nodeDriver_isNode γn id n.loc ds st.hardState $$ Htok
  ihave %Hgid := EtcdGrove.isNode_id γn id n.loc $$ Hnode
  ihave %Hid0 : ⌜γn.id = id0⌝ $$ []
  · iunfold isNode at Hnode0
    icases Hnode0 with ⟨%γn0, -, #Hn0', -⟩
    icases isNode_id_agree γn γn0 id id0 n.loc $$ Hnode Hn0' with %He
    ipureintro; rw [Hgid]; exact He
  subst Hid0
  subst Hgid
  iunfold isReadyChan at Hrc
  icases Hrc with ⟨%nv, #Hn0, %Hch⟩
  ihave #Hnode' := Hnode
  iunfold EtcdGrove.isNodeChan at Hnode'
  icases Hnode' with ⟨%nv', %r, %lok, #Hnode'⟩
  iNamed Hnode'
  icombine Hn0 Hn gives %Hnv
  subst Hnv
  ihave #Hrc' : EtcdGrove.isReadyChanRaw γn ch $$ []
  · unfold EtcdGrove.isReadyChanRaw; rw [Hch]; iexact Hreadyc
  have Hlen : st.delivered.length = ds.length := by rw [← Hds, strip_length]
  iexists γn, γn.id, ds
  iframe Hrc' Htok
  iintro %rd ⟨%ce, %es, %ms, %p', %L, Hdata, Hbusy, Hcut, Hel⟩
  -- (2026-11-12, trace-check implementation step 1) the claim, at the node's names
  ihave Hcl := readyToksClaim_of_elem n γ N γn ms Hnok $$ Htab Hel
  iunfold readyCut at Hcut
  icases Hcut with ⟨%x, %S', %W, %ss, Hdx, Hbw, Hpend, %HS', #HtS', #Hss, #Hself, #Hmw, #Hlead, #Hmss, #Hsrcs, #Hobs, %Hrf, %Hdtv, #Hlw⟩
  ihave #Hself' : iprop(□ (⌜0 < γ.raft.reBoot.length ∧ ∃ role, ss = some (γn.id, role)⌝ -∗
      enteredPositive γ.raft γn.id)) $$ []
  · iintro !> %hg
    obtain ⟨hb, role, he⟩ := hg
    subst ss
    rw [← Hγr] at hb ⊢
    iunfold readySelf at Hself
    iapply Hself $$ %role Hss
    ipureintro; exact List.ne_nil_of_length_pos hb
  ihave #HsrcsN : snapSources γ n γn.id p'.Term' ms (dlvAfter ds ce L).length (L.map (fun l => l.snap.Metadata'.Index')) $$ []
  · unfold snapSources; iexists γn; iframe Htab; rw [← Hγr]; iframe Hsrcs Hobs
  ihave #Hmss' : iprop([∗list] q ∈ ms, snapToOk γ.raft γn.id q.st) $$ []
  · rw [← Hγr]; iexact Hmss
  ihave %Hx := dghostVar_agree _ _ _ _ _ $$ Hdur Hdx
  subst Hx
  -- (2026-11-29) the batch's durable log through its commit index, committed
  icases pendBatch_committed γn.raft γn.id γn.gen S' W $$ Hpend with ⟨Hpend, %fpc, %Hfpc, #Hcmc⟩
  imod api_committed_lb γ N ⊤ CoPset.subseteq_top ((fpc ++ S'.ents).take (uint.nat S'.commit))
    $$ Hci [Hcmc] with ⟨#Hcmc, -⟩
  · rw [Hγr]; iexact Hcmc
  cases L with
  | none =>
    iunfold readyDataL at Hdata
    iunfold readyData at Hdata
    icases Hdata with ⟨#Hce, #Hcom, #Hes, Hout, #Hfz, Hmsgs, Hmo, -, Htks, ⟨%sts, Hsts, Hrs⟩,
      ⟨%h, Hhs, %Hp'⟩, #Hhw, -, %Hnull, #Hidx, %Hix⟩
    icases readyMsgs_own_split γ N γn Hγr ms $$ Hmo Htks with ⟨Hmo, #Htl⟩
    -- (raft-entsize §2) the messages and entries handed out, into the handed-out set
    ihave #Hoinv := clusterInv_out γ N $$ Hci
    imod msgOuts_insert γ N ⊤ CoPset.subseteq_top ms $$ Hoinv Hmo with Hmo
    ihave #HesZ : entsROz γ.raft.maxData.isSome rd.Entries' es $$ []
    · rw [← Hγr]; iexact Hes
    imod readyEntsU_intro γ ⊤ CoPset.subseteq_top rd.Entries' es $$ Hoinv HesZ with #HesO
    imod api_committed_lb γ N ⊤ CoPset.subseteq_top (ds ++ ce) $$ Hci [Hcom] with ⟨#Hlb, %HidxOk⟩
    · rw [Hγr]; iexact Hcom
    imod api_readStates γ N ⊤ CoPset.subseteq_top sts $$ Hci [Hrs] with Hrs
    · rw [← Hγr]; iexact Hrs
    imod api_leaderMsgs γ N ⊤ CoPset.subseteq_top γn Hγr Hγb HU ms
      (roleAfter st.role ss = StateLeader) $$ Hci Hpool Hlead Htl with #Hlm
    -- (2026-10-31) the witness of the hard state handed out, bounding the log delivered
    -- (keepfix (c)) the budget covers its term: the entered term's (`readyCut`'s)
    have HtP : S'.term = p'.Term' := by rw [HS']; simp [readyDurable, RaftState.next]
    imod hsCommitted_of_raft γ N ⊤ CoPset.subseteq_top p' (ds ++ ce).length $$ Hci [Hhw] [] with #Hhc
    · rw [← Hγr]; iexact Hhw
    · rw [← Hγb, ← HtP]; iexact HtS'
    iunfold readyIdx at Hidx
    icases Hidx with ⟨%Lx, #Hlr, %HLx⟩
    imod lastRec_receipt γn.raft Lx $$ Hlr with #Hrcp
    ihave %Hrl := preceipt_lt _ $$ Hrcp
    have Hce : LogEntry.toEntries (strip ce) st.delivered.length = ce := by
      apply toEntries_strip
      intro k e Hk
      have := HidxOk (ds.length + k) e
        (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact Hk)
      rw [this, Hlen]; push_cast; omega
    ihave #Hlb' : isCommittedLogLb γ (st.delivered ++ strip ce) $$ []
    · rw [← Hds, ← strip_append]; iexact Hlb
    -- (2026-11-03, R2b-1 stage 1) the delivered log's lower bound, before *enter* takes the token
    ihave ⟨Hbusy, #Hdlbn⟩ : nodeDriverBusy γn γn.id n.loc (dlvAfter ds ce none) es p' none ∗
        dlvLb γn (dlvAfter ds ce none) $$ [Hbusy]
    · iunfold nodeDriverBusy at Hbusy
      icases Hbusy with ⟨#Hbn, #Hdlb, Hbr⟩
      iframe Hdlb
      unfold nodeDriverBusy
      iframe Hbn Hdlb Hbr
    ihave #Hdlbn' : dlvLb γn (ds ++ ce) $$ []
    · iExactEq Hdlbn; rfl
    ihave #Hlw2 : lagWitD γn.raft γn.id st.durable (st.afterReady (strip ce) es h none ss).hardState.Term'
        (Option.map (fun x : SnapLoan => x.snap) none) es $$ []
    · iExactEq Hlw; rw [Hp'] <;> exact rfl
    ihave Henter := readyEnterAtI_intro n γ N γn st (st.afterReady (strip ce) es h none ss) (ds ++ ce) es none
      ms S' W Hnok HU HNs Hγs (by rw [strip_append, Hds]; rfl) Hdyn rfl
      (by rw [HS', Hp']; rfl) rfl
      (by rw [show (st.afterReady (strip ce) es h none ss).hardState = p' from Hp'.symm, ← Hγr]; exact Hdtv) $$ Hci Hpool [] [] Htab [] Hnode [Hbusy] [] Hdur Hdx [Hbw] Hpend HtS' Hmw Htl Hlw2
    · iExactEq Hlb'; rfl
    · have Hn : (st.delivered ++ strip ce).length = (ds ++ ce).length := by
        rw [List.length_append, List.length_append, strip_length, Hlen]
      rw [show (st.afterReady (strip ce) es h none ss).hardState = p' from Hp'.symm]
      iExactEq Hhc; simp only [NodeDriverState.afterReady]; rw [Hn]
    · iExactEq Hkey; rfl
    · rw [show (st.afterReady (strip ce) es h none ss).hardState = p' from Hp'.symm,
        show ds ++ ce = dlvAfter ds ce none from rfl]
      iexact Hbusy
    · itrivial
    · iExactEq Hbw; rfl
    imodintro
    iexists strip ce, es, h, none, ms, ss
    isplitl []
    · rw [← Hp']; simp only [NodeDriverState.afterReady, dlvAfter, List.length_append, strip_length, Hlen] at *; iexact HsrcsN
    isplitl []
    · unfold committedEntriesAt; rw [Hce]; iexact Hce
    isplitl []
    · iexact Hlb'
    isplitl [Hsts Hrs]
    · iexists sts; iframe Hsts Hrs
    isplitl [Hes Hout Hmsgs Hmo Hhs]
    · unfold readyRest
      iframe HesO Hmsgs Hmo Hhs Hss Hmss' Hself'
      isplitr
      · ipureintro
        refine ⟨Lx, HLx.1, HLx.2.1, ?_, by rw [← Hγr]; omega⟩
        have := HLx.2.2
        simp only [List.length_append, strip_length] at this ⊢
        omega
      isplitl; rotate_left
      · isplitl []
        · ipureintro
          exact readyRestFacts_of_none st ds ce es h p' Hp' Hlen Hce Hrf
        iexists fpc
        rw [show readyDurable st.durable (phsNext st.hardState h) none es = S' by rw [HS', Hp']]
        iframe Hcmc
        ipureintro; exact Hfpc
      unfold readySnap
      isplitr
      · ipureintro; exact Hnull
      rw [← Hγs, Hce, Hlen]
      iframe Hfz
      isplitl [Hout]
      · iExactEq Hout
        rfl
      ipureintro
      intro e0 he
      obtain ⟨h1, h2⟩ := Hix e0 he
      refine ⟨h1, fun j e hj hle => ?_⟩
      unfold strip at hj
      rw [List.getElem?_map] at hj
      cases hce : ce[j]? with
      | none => rw [hce] at hj; cases hj
      | some e' =>
        rw [hce] at hj
        simp only [Option.map_some, Option.some.injEq] at hj
        subst hj
        try rw [Hlen] at hle
        try rw [Hlen]
        rw [h2 j e' hce hle]
        rfl
    isplitr
    · iexact Hlm
    isplitl [Henter]
    · iexact Henter
    -- (2026-11-03, R2b-1 stage 1) the delivered log and the hard state's committed fact
    isplitr
    · iunfold deliveredLogLb
      isplitr
      · iexists γn, γn.id, ds ++ ce
        iframe Hnode Hdlbn'
        isplitr
        · ipureintro; exact ⟨Hnok, by rw [strip_append, Hds]; rfl⟩
        iright; iexact Htab
      · iExactEq Hlb'; rfl
    · isplitl []
      · ihave #Hhc' := hsCommitted_disj γ N _ _ $$ Hhc
        iExactEq Hhc'
        rw [Hp']
        simp only [NodeDriverState.afterReady, List.length_append, strip_length, Hlen]
      iexact Hcl
  | some l =>
    iunfold readyDataL at Hdata
    iunfold readySnapData at Hdata
    icases Hdata with ⟨#Hce, #Hcom, #Hes, Hmsgs, Hmo, -, Htks, ⟨%sts, Hsts, Hrs⟩,
      ⟨%h, Hhs, %Hp'⟩, #Hhw, -, #Hidx, Hsnap, #Hdlv, #Hloc, %Hbl, %Hrns, #HD, -, %Hfacts, Hout⟩
    obtain ⟨Hptr, Hce0, Hpre, Hlt, Hdl, Hpos, H61, Hfl, Hind⟩ := Hfacts
    subst Hce0
    icases readyMsgs_own_split γ N γn Hγr ms $$ Hmo Htks with ⟨Hmo, #Htl⟩
    -- (raft-entsize §2) the messages and entries handed out, into the handed-out set
    ihave #Hoinv := clusterInv_out γ N $$ Hci
    imod msgOuts_insert γ N ⊤ CoPset.subseteq_top ms $$ Hoinv Hmo with Hmo
    ihave #HesZ : entsROz γ.raft.maxData.isSome rd.Entries' es $$ []
    · rw [← Hγr]; iexact Hes
    imod readyEntsU_intro γ ⊤ CoPset.subseteq_top rd.Entries' es $$ Hoinv HesZ with #HesO
    ihave ⟨Hrng, #Hgv⟩ : (∃ (k : Nat) (old : List EntryM), ⌜k ≤ uint.nat l.snap.Metadata'.Index'⌝ ∗
        storLog γn.stor k (DFrac.own 1) old ∗ storEnd γn.stor (k + old.length)) ∗
        storGiven γn.sn (uint.nat l.snap.Metadata'.Index') $$ [Hout]
    · iExactEq Hout; rfl
    imod api_committed_lb γ N ⊤ CoPset.subseteq_top (ds ++ []) $$ Hci [Hcom] with ⟨#Hlb, -⟩
    · rw [Hγr]; iexact Hcom
    imod api_committed_lb γ N ⊤ CoPset.subseteq_top l.dlv $$ Hci [Hdlv] with ⟨#Hlbd, %Hidxd⟩
    · rw [Hγr]; iexact Hdlv
    imod api_readStates γ N ⊤ CoPset.subseteq_top sts $$ Hci [Hrs] with Hrs
    · rw [← Hγr]; iexact Hrs
    imod api_leaderMsgs γ N ⊤ CoPset.subseteq_top γn Hγr Hγb HU ms
      (roleAfter st.role ss = StateLeader) $$ Hci Hpool Hlead Htl with #Hlm
    -- (2026-10-31) the witness of the hard state handed out, bounding the log up to the snapshot
    -- (keepfix (c)) the budget covers its term: the entered term's (`readyCut`'s)
    have HtP : S'.term = p'.Term' := by rw [HS']; simp [readyDurable, RaftState.next]
    imod hsCommitted_of_raft γ N ⊤ CoPset.subseteq_top p' l.dlv.length $$ Hci [Hhw] [] with #Hhc
    · rw [← Hγr]; iexact Hhw
    · rw [← Hγb, ← HtP]; iexact HtS'
    imod snapshotCert_of_raft γ N ⊤ CoPset.subseteq_top _ $$ Hci [HD] with #Hcert
    · rw [← Hγr]; iexact HD
    iunfold readyIdx at Hidx
    icases Hidx with ⟨%Lx, #Hlr, %HLx⟩
    imod lastRec_receipt γn.raft Lx $$ Hlr with #Hrcp
    ihave %Hrl := preceipt_lt _ $$ Hrcp
    -- the committed log handed out, certified for the storage
    ihave ⟨Hbusy, #Hdlb0⟩ : nodeDriverBusy γn γn.id n.loc (dlvAfter ds [] (some l)) es p' (some l) ∗
        dlvLb γn (dlvAfter ds [] (some l)) $$ [Hbusy]
    · iunfold nodeDriverBusy at Hbusy
      icases Hbusy with ⟨#Hbn, #Hdlb, Hbr⟩
      iframe Hdlb
      unfold nodeDriverBusy
      iframe Hbn Hdlb Hbr
    ihave #Hdlb : dlvLb γn l.dlv $$ []
    · iExactEq Hdlb0; rfl
    ihave #Hdcl : nodeCommitLbU γ st.key (uint.nat l.snap.Metadata'.Index') $$ []
    · have hl : (strip l.dlv).length = uint.nat l.snap.Metadata'.Index' := by
        rw [strip_length, Hdl]; rfl
      rw [← hl]
      iapply nodeCommitLbU_of_dlvLb γ st.key γn l.dlv
      iframe Hkey Hdlb Hlbd
    ihave #Hlw2 : lagWitD γn.raft γn.id st.durable (st.afterReady [] es h (some l) ss).hardState.Term'
        (Option.map (fun x : SnapLoan => x.snap) (some l)) es $$ []
    · iExactEq Hlw; rw [Hp'] <;> exact rfl
    ihave Henter := readyEnterAtI_intro n γ N γn st (st.afterReady [] es h (some l) ss) l.dlv es (some l)
      ms S' W Hnok HU HNs Hγs rfl Hdyn rfl
      (by rw [HS', Hp']; rfl) rfl
      (by rw [show (st.afterReady [] es h (some l) ss).hardState = p' from Hp'.symm, ← Hγr]; exact Hdtv) $$ Hci Hpool [] [] Htab [] Hnode [Hbusy] [] Hdur Hdx [Hbw] Hpend HtS' Hmw Htl Hlw2
    · iExactEq Hlbd; rfl
    · rw [show (st.afterReady [] es h (some l) ss).hardState = p' from Hp'.symm]
      iExactEq Hhc; simp only [NodeDriverState.afterReady]; rw [strip_length]
    · iExactEq Hkey; rfl
    · rw [show (st.afterReady [] es h (some l) ss).hardState = p' from Hp'.symm]
      iExactEq Hbusy; rfl
    · iexact Hgv
    · iExactEq Hbw; rfl
    imodintro
    iexists [], es, h, some l, ms, ss
    isplitl []
    · rw [← Hp']; simp only [NodeDriverState.afterReady, dlvAfter, strip_length] at *; iexact HsrcsN
    isplitl []
    · unfold committedEntriesAt LogEntry.toEntries; simp only [List.mapIdx_nil]
      iexact Hce
    isplitl []
    · have e : st.delivered ++ [] = strip (ds ++ []) := by rw [List.append_nil, List.append_nil, Hds]
      rw [e]; iexact Hlb
    isplitl [Hsts Hrs]
    · iexists sts; iframe Hsts Hrs
    isplitl [Hes Hmsgs Hmo Hhs Hsnap Hrng]
    · unfold readyRest
      iframe HesO Hmsgs Hmo Hhs Hss Hmss' Hself'
      isplitr
      · ipureintro
        refine ⟨Lx, HLx.1, HLx.2.1, ?_, by rw [← Hγr]; omega⟩
        have := HLx.2.2
        simp only [List.length_append, strip_length, List.length_nil] at this ⊢
        omega
      isplitl; rotate_left
      · isplitl []
        · ipureintro
          exact readyRestFacts_of_some st ds es h p' l Hp' Hrf
        iexists fpc
        rw [show readyDurable st.durable (phsNext st.hardState h) (some l) es = S' by rw [HS', Hp']]
        iframe Hcmc
        ipureintro; exact Hfpc
      unfold readySnap
      dsimp only
      iframe Hsnap Hlbd Hcert Hdcl
      isplitr
      · ipureintro
        refine ⟨(toEntries_strip l.dlv 0 (IdxOk_base Hidxd)).symm, Hptr, rfl,
          by rw [← Hds]; exact strip_prefix Hpre, by rw [Hlen]; exact Hlt, ?_, Hpos, H61, Hfl, Hind⟩
        rw [Hdl]; rfl
      isplitl [Hrng]
      · rw [← Hγs]; iexact Hrng
      isplitr
      · unfold nodeAppliedLbU
        iright
        iexists γn.sn
        iframe Hkey
        iright
        ileft
        iunfold storGiven at Hgv; iexact Hgv
      isplitr
      · iExactEq Hloc
        first | rw [Hγr] | rw [← Hγr] | simp only [Hγr]
      isplitr
      · ipureintro; rw [← Hγr]; exact Hbl
      ipureintro; rw [← Hγr, Hrns]; decide
    isplitr
    · iexact Hlm
    isplitl [Henter]
    · iexact Henter
    -- (2026-11-03, R2b-1 stage 1) the delivered log and the hard state's committed fact
    isplitr
    · iunfold deliveredLogLb
      isplitr
      · iexists γn, γn.id, l.dlv
        iframe Hnode Hdlb
        isplitr
        · ipureintro; exact ⟨Hnok, rfl⟩
        iright; iexact Htab
      · iExactEq Hlbd; rfl
    · isplitl []
      · ihave #Hhc' := hsCommitted_disj γ N _ _ $$ Hhc
        iExactEq Hhc'
        rw [Hp']
        simp only [NodeDriverState.afterReady, strip_length]
      iexact Hcl




end nodeHeap2977

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap4196
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem node.wp_readyRecv_impl : node.readyRecv.spec (GF := GF) (hG := hG) := by
  intro n ch γ N id0 st Hh
  iintro %Φ ⟨#Hrc, #Hnode0, Hdrv⟩ HΦ
  icases readyRecv_open n ch γ N id0 st Hh $$ Hrc Hnode0 Hdrv
    with ⟨%γn, %id, %ds, #Hrc', Htok, Hk⟩
  iapply wp_fupd
  iapply node_ready_receive γn id n.loc ch ds st.hardState $$ [Htok]
  · iframe Hrc' Htok
  iintro !> %rd Hraw
  imod Hk $$ %rd Hraw with Hpost
  imodintro
  iapply HΦ
  iapply readyPostT_post $$ Hpost




end nodeHeap4196

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap3311
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- Raft's `Ready` receive as a channel receive's update (`node_ready_receive`'s). -/
theorem node_ready_recvAu (γn : NodeNames) (id : w64) (n : NodeH) (ch : Loc) (ds : List EntryM)
    (p : HardStateM) (Φ : Ready → Bool → IProp GF) :
    ⊢ £ 1 ∗ £ 1 -∗ EtcdGrove.isReadyChanRaw γn ch -∗ EtcdGrove.nodeDriverChan γn id n.loc ds p -∗
      ▷ (∀ rd : Ready, (∃ (ce es : List EntryM) (ms : List QMsg) (p' : HardStateM)
          (L : Option SnapLoan), readyDataL γn rd ds ce es ms p p' L ∗
          nodeDriverBusy γn id n.loc (dlvAfter ds ce L) es p' L ∗ readyCut γn rd ds ce es ms p p' L ∗
          gateTr γn.raft.reTrace (rtkElem γn.esc ms)) -∗
          Φ rd true) -∗
      recvAu γn.readyc Ready Φ := by
  iintro Hlc #Hrc Hdrv HΦ
  iunfold EtcdGrove.nodeDriverChan at Hdrv
  icases Hdrv with ⟨#Hnode, Hds, -, Hesc, Hreq⟩
  unfold EtcdGrove.isReadyChanRaw
  iapply handshake_receive_au γn.readyc ch (readyP γn) iprop(True) Φ
    $$ Hlc Hrc [] [HΦ Hds Hreq Hesc]
  · itrivial
  inext
  iintro %rd HP
  unfold readyP
  icases HP with ⟨%d, %ce, %es, %ms, %p0, %p', %L, Hd, Hrof, Hdata, #Hlb, #Hk, #Hld, Hcut, Hel⟩
  ihave %Heq := dghostVar_agree _ _ _ _ _ $$ Hd Hds
  cases Heq
  iapply HΦ
  iexists ce, es, ms, p', L
  iframe Hdata Hcut Hel
  unfold nodeDriverBusy
  iframe Hnode Hld Hesc
  isplitr
  · unfold dlvLb; iframe Hlb Hk
  iexists ds, ce, p
  iframe Hd Hds Hrof Hreq
  ipureintro; rfl




end nodeHeap3311

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap4008
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **Receiving a `Ready` as a channel's receive, traced** (2026-11-12, trace-check implementation
step 1: the draft's `isReadyChan_recvAu` with the driver's claim, `readyPostT`). -/
theorem isReadyChan_recvAuT_impl (n : NodeH) (ch : Loc) (γ : Cluster) (N : Namespace) (id : w64)
    (st : NodeDriverState) (Φ : Ready → Bool → IProp GF) (Hh : st.handling = none) :
    ⊢ isReadyChan (GF := GF) n γ N ch -∗ isNode n γ N id -∗ nodeDriver n γ N st -∗
      ∃ γc : ChanNames, isChan ch γc Ready ∗
        (£ 1 ∗ £ 1 -∗ ▷ (∀ rd : Ready, readyPostT n γ N id st rd -∗ Φ rd true) -∗
          recvAu γc Ready Φ) := by
  iintro #Hrc #Hnode0 Hdrv
  icases readyRecv_open n ch γ N id st Hh $$ Hrc Hnode0 Hdrv
    with ⟨%γn, %id', %ds, #Hrc', Htok, Hk⟩
  iexists γn.readyc
  isplitr
  · iunfold EtcdGrove.isReadyChanRaw at Hrc'
    iunfold isHandshake at Hrc'
    icases Hrc' with ⟨#Hc, -⟩
    iexact Hc
  iintro Hlc HΦ
  iapply recvAu_wand_fupd γn.readyc Ready
    (fun rd ok => iprop(⌜ok = true⌝ ∗ (∃ (ce es : List EntryM) (ms : List QMsg) (p' : HardStateM)
          (L : Option SnapLoan), readyDataL γn rd ds ce es ms st.hardState p' L ∗
          nodeDriverBusy γn id' n.loc (dlvAfter ds ce L) es p' L ∗
          readyCut γn rd ds ce es ms st.hardState p' L ∗
          gateTr γn.raft.reTrace (rtkElem γn.esc ms)) ∗
        (∀ rd : Ready, readyPostT n γ N id st rd -∗ Φ rd true))) Φ
    $$ [Htok Hlc HΦ] [Hk]
  · iapply node_ready_recvAu γn id' n ch ds st.hardState $$ Hlc Hrc' Htok
    inext
    iintro %rd Hraw
    iframe Hraw HΦ
    ipureintro; rfl
  iintro %rd %ok ⟨%Hok, Hraw, HΦ⟩
  subst Hok
  imod Hk $$ %rd Hraw with Hpost
  iapply HΦ $$ Hpost




end nodeHeap4008

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

section nodeHeap4046
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **Receiving a `Ready` as a channel's receive** (the draft's `isReadyChan_recvAu`): the traced
law's instance, the claim dropped. -/
theorem isReadyChan_recvAu_impl (n : NodeH) (ch : Loc) (γ : Cluster) (N : Namespace) (id : w64)
    (st : NodeDriverState) (Φ : Ready → Bool → IProp GF) (Hh : st.handling = none) :
    ⊢ isReadyChan (GF := GF) n γ N ch -∗ isNode n γ N id -∗ nodeDriver n γ N st -∗
      ∃ γc : ChanNames, isChan ch γc Ready ∗
        (£ 1 ∗ £ 1 -∗ ▷ (∀ rd : Ready, readyPost n γ N id st rd -∗ Φ rd true) -∗
          recvAu γc Ready Φ) := by
  iintro #Hrc #Hnode0 Hdrv
  icases isReadyChan_recvAuT_impl n ch γ N id st Φ Hh $$ Hrc Hnode0 Hdrv with ⟨%γc, #Hc, Hau⟩
  iexists γc
  iframe Hc
  iintro Hlc HΦ
  iapply Hau $$ Hlc
  inext
  iintro %rd Hpost
  iapply HΦ
  iapply readyPostT_post $$ Hpost



end nodeHeap4046

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end node

/-! ## Proposals -/

section propose
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- **A key registered** with the trivial predicate: the adapter registers it the first time
(`prop_register_at`, with the client's fresh token, which the adapter holds). -/
theorem api_key_register (γ : Cluster) (N : Namespace) (E : CoPset) (HE : ↑N ⊆ E)
    (k : List w8) :
    ⊢ clusterInv (GF := GF) γ N ={E}=∗ propIs γ.raft k (fun _ => iprop(True)) := by
  iintro #Hci
  ihave #Hci' := Hci
  iunfold clusterInv at Hci'
  icases Hci' with ⟨%HNs, #Hcinv, #Hinv, #HspT, -⟩
  ihave Hat : |={E}=> propIsAt γ.raft k γ.trueQ $$ []
  · unfold apiInv apiInvBody
    have Ha := apiN_sub N HE
    iinv Hinv with ⟨%L, %F, %RF, %RL, >HrL, >%Hidx, >Hfull, >Hops, >HF, >#HFok, >#Hcf, >HRF, >#HRk, #HRFok, HRL⟩
      Hclose
    cases HFk : F !! k with
    | some u =>
      imod Hclose $$ [HrL Hfull Hops HF HRF HRL] with -
      · inext
        iexists L, F, RF, RL
        iframe HrL Hfull Hops HF HFok Hcf HRF HRk HRFok HRL
        ipureintro; exact Hidx
      imodintro
      iunfold freshOk at HFok
      iapply HFok $$ %k %(by cases u; exact HFk)
    | none =>
      imod ghost_map_insert k () HFk $$ HF with ⟨HF, Hfr⟩
      have HrN : ↑(raftN γ.raft) ⊆ E \ ↑(apiN N) := by
        intro p hp
        unfold raftN at hp; rw [HNs] at hp
        rw [Iris.Std.LawfulSet.mem_diff]
        exact ⟨raftN_sub N HE p hp,
          fun h => ndot_ne_disjoint N (show "raft" ≠ "api" by decide) p ⟨hp, h⟩⟩
      imod prop_register_at γ.raft (E \ ↑(apiN N)) k γ.trueQ HrN $$ Hcinv [Hfr] with #Hat
      · unfold propFresh; iexact Hfr
      imod Hclose $$ [HrL Hfull Hops HF HRF HRL] with -
      · inext
        iexists L, GMap.insert k () F, RF
        iframe HrL Hfull Hops HF HRF HRk HRFok Hcf HRL
        isplitr
        · ipureintro; exact Hidx
        unfold freshOk
        imodintro
        iintro %k' %Hk'
        have := (GMap.lookup_insert_Some F k k' () ()).1 Hk'
        rcases this with ⟨rfl, -⟩ | ⟨-, h⟩
        · iexact Hat
        · iapply HFok $$ %k' %h
      imodintro
      iexact Hat
  imod Hat with #Hat
  imodintro
  iapply propIsAt_propIs $$ Hat HspT

/-- **A proposal's update for raft, from the client's**: when raft appends the proposal's entry
(of the key `entKey ty data`, so of type `ty` and bytes `data`), the client's update runs, at the
entry's term; both logs grow by it. -/
theorem api_propAu1 (γ : Cluster) (N : Namespace) (ty : w32) (data : List w8)
    (_Hnf : ¬ Filler ty data) (HNs : γ.raft.reNs = N .@ "raft") :
    ⊢ apiInv (GF := GF) γ N -∗
      AU <{ ∃∃ (ops : List LogEntry), ownCommittedOps γ ops }> @ ⊤ \ ↑N, ∅
         <{ ∀∀ (t : w64), ownCommittedOps γ (ops ++ [⟨t, ty, data⟩]), COMM True }> -∗
      propAu1 γ.raft (entKey ty data) (fun _ => iprop(True)) := by
  iintro #Hinv Hau
  unfold propAu1
  iauintro
  unfold atomic_acc apiInv apiInvBody
  have Hsub : (↑(apiN N) : CoPset) ⊆ ⊤ \ ↑(raftN γ.raft) := by
    unfold raftN; rw [HNs]; exact apiN_sub_raft N
  iinv Hinv with ⟨%L, %F, %RF, %RL, >HrL, >%Hidx, >Hfull, >Hops, >HF, >#HFok, >#Hcf, >HRF, >#HRk, #HRFok, HRL⟩ Hclose
  have Hm : (⊤ \ ↑N : CoPset) ⊆ (⊤ \ ↑(raftN γ.raft)) \ ↑(apiN N) := by
    unfold raftN; rw [HNs]; exact mask_api_raft N
  imod (fupd_mask_subseteq (PROP := IProp GF) Hm) with Hback
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%ops, Hown, Hucl⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists L
  iframe HrL
  imodintro
  isplit
  · -- abort: the client's update back
    iintro HrL
    icases Hucl with ⟨Habort, -⟩
    imod Habort $$ Hown with Hau
    imod Hback with -
    imod Hclose $$ [HrL Hfull Hops HF HRF HRL] with -
    · inext
      iexists L, F, RF, RL
      iframe HrL Hfull Hops HF HFok Hcf HRF HRk HRFok HRL
      ipureintro; exact Hidx
    imodintro
    iexact Hau
  · -- commit: the entry holds the proposal's key
    iintro %e ⟨HrL, #He, %HeIdx⟩
    icases Hucl with ⟨-, Hcommit⟩
    iunfold entDataIs at He
    iunfold propDataIs at He
    icases He with ⟨⟨%Hek, -⟩, -⟩
    obtain ⟨Hkey, Hnf', Hdec⟩ := Hek
    ihave #Hen := ev2At_nonfiller γ.raft L e Hnf'
    ihave #Hcf' := cmtFacts_snoc γ L e Hdec $$ Hcf Hen
    obtain ⟨Hty, Hd⟩ := entKey_inj Hkey
    have Hx : LogEntry.ofEntryM e = ⟨e.Term', ty, data⟩ := by
      unfold LogEntry.ofEntryM; rw [Hty, Hd]
    have Hxf : ¬ ((LogEntry.ofEntryM e).isFiller ∨ (LogEntry.ofEntryM e).isEmptyV2) :=
      fun h => Hnf' ((isFiller_ofEntryM e).1 h)
    iunfold ownCommittedOps at Hown
    icases Hown with ⟨Hown, -⟩
    ihave %Hag := monoListAuthOwn_agree $$ Hops Hown
    obtain ⟨-, Hops_eq⟩ := Hag
    subst Hops_eq
    icombine Hops Hown as Hops
    imod monoListAuthOwn_update_app [LogEntry.ofEntryM e] $$ Hops with ⟨Hops, #Holb⟩
    imod monoListAuthOwn_update_app [LogEntry.ofEntryM e] $$ Hfull with ⟨Hfull, #Hflb⟩
    icases ((monoListAuthOwn_fractional (GF := GF) γ.ops
        (opsOf (strip L) ++ [LogEntry.ofEntryM e])).fractional (1 : Qp).half (1 : Qp).half).1
      $$ [Hops] with ⟨Hops, Hown⟩
    · rw [Qp.half_add_half]; iexact Hops
    have Hstrip : strip (L ++ [e]) = strip L ++ [LogEntry.ofEntryM e] := by
      rw [strip_append]; rfl
    have Hopsn : opsOf (strip (L ++ [e])) = opsOf (strip L) ++ [LogEntry.ofEntryM e] := by
      rw [Hstrip, opsOf_snoc_op _ _ Hxf]
    isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
    imod Hcommit $$ %e.Term' [Hown] with -
    · unfold ownCommittedOps
      rw [← Hx]
      iframe Hown
      iexists strip (L ++ [e])
      unfold isCommittedLogLb
      rw [Hopsn, Hstrip]
      isplitl []
      · iright; iframe Hflb Holb
        isplitl []
        · ipureintro; have := HeIdx.2; have := HeIdx.1
          simp only [List.length_append, List.length_singleton, strip_length] at *; push_cast; omega
        unfold cmtFactsS
        iexists L ++ [e]
        iframe Hcf'
        ipureintro; exact Hstrip
      ipureintro; rfl
    imod Hback with -
    imod Hclose $$ [HrL Hfull Hops HF HRF HRL] with -
    · inext
      iexists L ++ [e], F, RF, RL
      rw [Hopsn, Hstrip]
      iframe HrL Hfull Hops HF HFok Hcf' HRF HRk HRFok HRL
      ipureintro
      refine ⟨IdxOk_snoc Hidx.1 HeIdx.1, ?_⟩
      have := HeIdx.2; simp only [List.length_append, List.length_singleton]; push_cast; omega
    imodintro
    imodintro
    itrivial


/-- (2026-10-29, S1) `api_propAu1` under `□?γ.raft.dup`: a persistent update for a persistent one in
a `dup` cluster, the update itself otherwise. -/
theorem api_propAu1_if (γ : Cluster) (N : Namespace) (ty : w32) (data : List w8)
    (Hnf : ¬ Filler ty data) (HNs : γ.raft.reNs = N .@ "raft") :
    ⊢ apiInv (GF := GF) γ N -∗
      □?γ.raft.dup (AU <{ ∃∃ (ops : List LogEntry), ownCommittedOps γ ops }> @ ⊤ \ ↑N, ∅
         <{ ∀∀ (t : w64), ownCommittedOps γ (ops ++ [⟨t, ty, data⟩]), COMM True }>) -∗
      □?γ.raft.dup propAu1 γ.raft (entKey ty data) (fun _ => iprop(True)) := by
  cases γ.raft.dup
  · exact api_propAu1 γ N ty data Hnf HNs
  · simp only [intuitionisticallyIf_true]
    iintro #Hinv #Hau
    imodintro
    iapply api_propAu1 γ N ty data Hnf HNs $$ Hinv Hau


end propose

section proposeHeap4247
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- The errors of a proposal. -/
theorem propErr_api (cd : context.ContextDesc (IProp GF)) (err : GoInterface) :
    propErr cd err ⊢
      ⌜err = interface.nil⌝ ∨ errStopped err ∨ errProposalDropped err ∨ ctxErr cd err := by
  unfold propErr nodeErr stepErr
  iintro ((%H | H | H) | (%H | H))
  · ileft; ipureintro; exact H
  · iright; ileft; iexact H
  · iright; iright; iright; iexact H
  · ileft; ipureintro; exact H
  · iright; iright; ileft; iexact H



end proposeHeap4247

section propose
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end propose

/-! ## Reads -/

section read
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- **Depositing a read** (raft's `read_deposit`, at a mask `E` around raft's namespace), its update
fired the first time by the caller's own means `Hfire` (which may borrow `R`) rather than by the
update itself: a caller that holds the client's half of the log (the adapter, its invariant open)
cannot let the update open its invariant again. -/
theorem read_deposit_with (γ : RaftNames) (E : CoPset) (c : List w8) (Qr : List EntryM → IProp GF)
    (φ : List EntryM → Prop) (R : IProp GF) (HE : ↑(raftN γ) ⊆ E) :
    ⊢ raftCommitInv (GF := GF) γ -∗ rdFresh γ c -∗ readAu γ Qr -∗ R -∗
      (∀ P, R -∗ ghostVar γ.reRLog (1 : Qp).half P ={(E \ ↑(raftRegN γ)) \ ↑(raftLogN γ)}=∗
        R ∗ ghostVar γ.reRLog (1 : Qp).half P ∗ □ Qr P ∗ ⌜φ P⌝) ={E}=∗
      R ∗ ∃ Lc, readReq γ c Lc ∗ isRead γ c Qr ∗ ⌜φ Lc⌝ := by
  iintro #Hinv Hfr #Hau HR Hfire
  ihave #Hri := raftCommitInv_reg γ $$ Hinv
  ihave #Hli := raftCommitInv_log γ $$ Hinv
  have HE1 := raftRegN_of HE
  unfold raftRegInv regsOwn
  iinv Hri with ⟨%l, >Hq2, Hregs⟩ Hclose2
  have HE2 := raftLogN_of_diff HE
  unfold raftLogInv raftLogInvBody logRest
  iinv Hli with ⟨%P, >HP, >#Hj, >Htbl, >Hwt, >#Hds, >Hq1⟩ Hclose1
  icases rlq_join γ P l $$ Hq1 Hq2 with ⟨%Heq, Hv⟩
  subst Heq
  iunfold regsAt at Hregs
  icases Hregs with ⟨%R0, %RR, Hprops, Hreads, #Hnoop⟩
  iunfold readsReg at Hreads
  icases Hreads with ⟨>Hra, Hs⟩
  ihave Hs := (BigSepM.bigSepM_later).1 $$ Hs
  cases HRc : RR !! c with
  | some r =>
    icases (BigSepM.bigSepM_delete (Φ := fun c r =>
      iprop(▷ (readSlot (GF := GF) γ r P ∗ rdFresh γ c))) HRc).1 $$ Hs
      with ⟨⟨-, >Hfr'⟩, -⟩
    unfold rdFresh
    ihave %Hne := ghostMapElem_ne γ.reRdFresh c c (DFrac.own 1) () () $$ Hfr Hfr'
    exact absurd rfl Hne
  | none =>
  imod Hfire $$ %P HR Hv with ⟨HR, Hv, #HQ, %Hφ⟩
  imod saved_pred_alloc Qr DFrac.discard trivial with ⟨%γq, #Hsp⟩
  imod ghost_map_insert_persist c ((γq, P) : GName × List EntryM) HRc $$ Hra
    with ⟨Hra, #Hel⟩
  ihave #Hslot : readSlot γ (γq, P) P $$ []
  · unfold readSlot
    iexists Qr
    iframe Hsp Hau
    isplitr
    · ipureintro; exact List.prefix_refl _
    imodintro
    iintro %n %Hn
    have : n = P.length := by simp at Hn; omega
    rw [this, List.take_length]
    iexact HQ
  ihave #HcP := ownCommitted_lb γ P $$ HP
  icases rlq_split γ P $$ Hv with ⟨Hq1, Hq2⟩
  imod Hclose1 $$ [HP Htbl Hwt Hq1] with -
  · inext
    iexists P
    iframe HP Hj Htbl Hwt Hds Hq1
  imod Hclose2 $$ [Hq2 Hprops Hra Hs Hfr] with -
  · iexists P
    iframe Hq2
    unfold regsAt readsReg
    inext
    iexists R0, Std.insert RR c (γq, P)
    iframe Hprops Hnoop Hra
    iapply (BigSepM.bigSepM_insert (Φ := fun c r =>
      iprop(readSlot (GF := GF) γ r P ∗ rdFresh γ c)) HRc).2
    iframe Hslot Hfr
    iexact Hs
  imodintro
  iframe HR
  iexists P
  isplitr
  · unfold readReq
    iexists γq
    iframe Hel HcP
  isplitr
  · unfold isRead
    iexists γq, P
    iframe Hel Hsp
  ipureintro; exact Hφ

/-- **Firing a read context's update** at the requested entries `opsOf l`, with the adapter's half
of them: they are the client's, and the update gives `□ Q` of them. -/
theorem api_fire_read (γ : Cluster) (N : Namespace) (E : CoPset) (HE : ⊤ \ ↑N ⊆ E)
    (Q : List LogEntry → IProp GF) (l : List LogEntry) :
    ⊢ monoListAuthOwn (GF := GF) γ.ops (1 : Qp).half (opsOf l) -∗ ctxAu γ N Q ={E}=∗
      monoListAuthOwn γ.ops (1 : Qp).half (opsOf l) ∗ □ Q (opsOf l) := by
  iintro Hops #Hau
  imod (fupd_mask_subseteq (PROP := IProp GF) HE) with Hback
  iunfold ctxAu at Hau
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%ops, Hown, Hucl⟩
  iunfold ownCommittedOps at Hown
  icases Hown with ⟨Hhalf, Hrest⟩
  ihave %Hag := monoListAuthOwn_agree $$ Hops Hhalf
  obtain ⟨-, Hops_eq⟩ := Hag
  subst Hops_eq
  icases Hucl with ⟨-, Hcommit⟩
  isimp only [tforall_nil, Std.Tele.app, ULift.down] at Hcommit
  imod Hcommit $$ [Hhalf Hrest] with #HQ
  · unfold ownCommittedOps; iframe Hhalf Hrest
  imod Hback with -
  imodintro
  iframe Hops HQ

/-- **A read context's update for raft**, from the client's: the log lent and returned, the
client's update fired at its requested entries. -/
theorem api_readAu (γ : Cluster) (N : Namespace) (Q : List LogEntry → IProp GF)
    (HNs : γ.raft.reNs = N .@ "raft") :
    ⊢ apiInv (GF := GF) γ N -∗ ctxAu γ N Q -∗ readAu γ.raft (qrOf Q) := by
  iintro #Hinv #Hau
  unfold readAu
  imodintro
  iauintro
  unfold atomic_acc apiInv apiInvBody
  have Hsub : (↑(apiN N) : CoPset) ⊆ ⊤ \ ↑(raftN γ.raft) := by
    unfold raftN; rw [HNs]; exact apiN_sub_raft N
  iinv Hinv with ⟨%L, %F, %RF, %RL, >HrL, >%Hidx, >Hfull, >Hops, >HF, >#HFok, >#Hcf, >HRF, >#HRk, #HRFok, HRL⟩ Hclose
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑(raftN γ.raft)) \ ↑(apiN N) from
    Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_nil, Std.Tele.app, ULift.down]
  iexists L
  iframe HrL
  isplit
  · iintro HrL
    imod Hclose2 with -
    imod Hclose $$ [HrL Hfull Hops HF HRF HRL] with -
    · inext
      iexists L, F, RF, RL
      iframe HrL Hfull Hops HF HFok Hcf HRF HRk HRFok HRL
      ipureintro; exact Hidx
    imodintro
    iempintro
  · iintro HrL
    imod Hclose2 with -
    have Hm : (⊤ \ ↑N : CoPset) ⊆ (⊤ \ ↑(raftN γ.raft)) \ ↑(apiN N) := by
      unfold raftN; rw [HNs]; exact mask_api_raft N
    imod api_fire_read γ N _ Hm Q (strip L) $$ Hops Hau with ⟨Hops, #HQ⟩
    imod Hclose $$ [HrL Hfull Hops HF HRF HRL] with -
    · inext
      iexists L, F, RF, RL
      iframe HrL Hfull Hops HF HFok Hcf HRF HRk HRFok HRL
      ipureintro; exact Hidx
    imodintro
    unfold qrOf
    iexact HQ

/-- (antithesis parity B1) **A trivial read update for raft**, from the adapter's invariant alone: the
log lent and returned unchanged. -/
theorem api_readAu_true (γ : Cluster) (N : Namespace) (HNs : γ.raft.reNs = N .@ "raft") :
    ⊢ apiInv (GF := GF) γ N -∗ readAu γ.raft (fun _ => iprop(True)) := by
  iintro #Hinv
  unfold readAu
  imodintro
  iauintro
  unfold atomic_acc apiInv apiInvBody
  have Hsub : (↑(apiN N) : CoPset) ⊆ ⊤ \ ↑(raftN γ.raft) := by
    unfold raftN; rw [HNs]; exact apiN_sub_raft N
  iinv Hinv with ⟨%L, %F, %RF, %RL, >HrL, >%Hidx, >Hfull, >Hops, >HF, >#HFok, >#Hcf, >HRF, >#HRk, #HRFok, HRL⟩ Hclose
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑(raftN γ.raft)) \ ↑(apiN N) from
    Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_nil, Std.Tele.app, ULift.down]
  iexists L
  iframe HrL
  isplit
  · iintro HrL
    imod Hclose2 with -
    imod Hclose $$ [HrL Hfull Hops HF HRF HRL] with -
    · inext
      iexists L, F, RF, RL
      iframe HrL Hfull Hops HF HFok Hcf HRF HRk HRFok HRL
      ipureintro; exact Hidx
    imodintro
    iempintro
  · iintro HrL
    imod Hclose2 with -
    imod Hclose $$ [HrL Hfull Hops HF HRF HRL] with -
    · inext
      iexists L, F, RF, RL
      iframe HrL Hfull Hops HF HFok Hcf HRF HRk HRFok HRL
      ipureintro; exact Hidx
    imodintro
    imodintro
    itrivial

/-- A lower bound of the committed log is no longer than the adapter's log. -/
theorem api_full_lb_len (γ : Cluster) (L : List EntryM) (l0 : List LogEntry) :
    ⊢ monoListAuthOwn (GF := GF) γ.full 1 (strip L) -∗ isCommittedLogLb γ l0 -∗
      monoListAuthOwn γ.full 1 (strip L) ∗ ⌜l0.length ≤ L.length⌝ := by
  iintro Hfull #Hl
  unfold isCommittedLogLb
  icases Hl with (%Hnil | ⟨#Hfl, -⟩)
  · iframe Hfull; ipureintro; subst Hnil; simp
  icases mono_list_auth_lb_valid $$ Hfull Hfl with %Hpre
  iframe Hfull
  ipureintro
  have := Hpre.2.length_le
  rw [strip_length] at this; exact this

/-- **A committed context's read deposited in raft**, the first time (raft's `read_deposit`, its
first firing by the adapter), or the deposit found. -/
theorem api_read_ensure (γ : Cluster) (N : Namespace) (c : List w8)
    (Q : List LogEntry → IProp GF) :
    ⊢ clusterInv (GF := GF) γ N -∗ isReadCtx γ N c Q ={⊤}=∗ ∃ Lc, readReq γ.raft c Lc := by
  iintro #Hci #Hctx
  ihave #Hci' := Hci
  iunfold clusterInv at Hci'
  icases Hci' with ⟨%HNs, #Hcinv, #Hinv, -⟩
  ihave #Hctx' := Hctx
  iunfold isReadCtx at Hctx'
  icases Hctx' with ⟨%γq, %l0, #Hel, #Hsp, #Hau, #Hl0⟩
  ihave #HrAu := api_readAu γ N Q HNs $$ Hinv Hau
  iunfold apiInv at Hinv
  unfold apiInvBody
  iinv Hinv with ⟨%L, %F, %RF, %RL, >HrL, >%Hidx, >Hfull, >Hops, >HF, >#HFok, >#Hcf, >HRF, >#HRk, #HRFok, HRL⟩
    Hclose
  cases HRc : RF !! c with
  | some u =>
    ihave #HRk' := HRk
    iunfold rdKeys at HRk'
    ihave #Hk := HRk' $$ %c %(by cases u; exact HRc)
    icases Hk with (#Hk | ⟨%Hl, -⟩)
    rotate_left
    · icases rdLent_ctx_absurd γ RL c γq l0 Q Hl $$ HRL Hel Hsp with >%Hf
      exact Hf.elim
    iunfold readKey at Hk
    icases Hk with ⟨%γq', %l0', %Lc, -, #Hrq, -⟩
    imod Hclose $$ [HrL Hfull Hops HF HRF HRL] with -
    · inext
      iexists L, F, RF, RL
      iframe HrL Hfull Hops HF HFok Hcf HRF HRk HRFok HRL
      ipureintro; exact Hidx
    imodintro
    iexists Lc
    iexact Hrq
  | none =>
    imod ghost_map_insert c () HRc $$ HRF with ⟨HRF, Hfr⟩
    have HrN : (↑(raftN γ.raft) : CoPset) ⊆ ⊤ \ ↑(apiN N) := by
      unfold raftN; rw [HNs]
      intro p hp
      rw [Iris.Std.LawfulSet.mem_diff]
      exact ⟨CoPset.subseteq_top p hp,
        fun h => ndot_ne_disjoint N (show "raft" ≠ "api" by decide) p ⟨hp, h⟩⟩
    have Hm : (⊤ \ ↑N : CoPset) ⊆
        ((⊤ \ ↑(apiN N)) \ ↑(raftRegN γ.raft)) \ ↑(raftLogN γ.raft) := by
      intro p hp
      rw [Iris.Std.LawfulSet.mem_diff] at hp
      have hN := hp.2
      simp only [Iris.Std.LawfulSet.mem_diff]
      refine ⟨⟨⟨hp.1, fun h => hN (apiN_sub N (fun _ h => h) p h)⟩, fun h => hN ?_⟩, fun h => hN ?_⟩
      · unfold raftRegN raftN at h; rw [HNs] at h
        exact nclose_subseteq N "raft" p (nclose_subseteq (N .@ "raft") "reg" p h)
      · unfold raftLogN raftN at h; rw [HNs] at h
        exact nclose_subseteq N "raft" p (nclose_subseteq (N .@ "raft") "log" p h)
    icases api_full_lb_len γ L l0 $$ Hfull Hl0 with ⟨Hfull, %Hl0L⟩
    imod read_deposit_with γ.raft (⊤ \ ↑(apiN N)) c (qrOf Q) (fun P => l0.length ≤ P.length)
        iprop(rLog γ.raft L ∗ monoListAuthOwn γ.ops (1 : Qp).half (opsOf (strip L))) HrN
      $$ Hcinv [Hfr] HrAu [HrL Hops] [] with ⟨⟨HrL, Hops⟩, %Lc, #Hrq, #Hrd, %HLc⟩
    · unfold rdFresh; iexact Hfr
    · iframe HrL Hops
    · iintro %P ⟨HrL, Hops⟩ Hv
      iunfold rLog at HrL
      ihave %Heq := ghostVar_agree γ.raft.reRLog P (1 : Qp).half L (1 : Qp).half $$ Hv HrL
      subst Heq
      imod api_fire_read γ N _ Hm Q (strip P) $$ Hops Hau with ⟨Hops, #HQ⟩
      imodintro
      iframe Hv Hops
      isplitl [HrL]
      · unfold rLog; iexact HrL
      isplitr
      · unfold qrOf; iexact HQ
      ipureintro; exact Hl0L
    imod Hclose $$ [HrL Hfull Hops HF HRF HRL] with -
    · inext
      iexists L, F, GMap.insert c () RF, RL
      iframe HrL Hfull Hops HF HFok Hcf HRF HRL
      isplitr
      · ipureintro; exact Hidx
      isplitr
      · unfold rdKeys
        imodintro
        iintro %c' %Hc'
        rcases (GMap.lookup_insert_Some RF c c' () ()).1 Hc' with ⟨rfl, -⟩ | ⟨-, h⟩
        · ileft
          unfold readKey
          iexists γq, l0, Lc
          iframe Hel Hrq
          ipureintro; exact HLc
        · iapply HRk $$ %c' %h
      · unfold rdFreshOk
        imodintro
        iintro %c' %Hc'
        rcases (GMap.lookup_insert_Some RF c c' () ()).1 Hc' with ⟨rfl, -⟩ | ⟨-, h⟩
        · ileft
          unfold readDep
          iexists γq, l0, Q
          iframe Hel Hsp Hrd
        · iapply HRFok $$ %c' %h
    imodintro
    iexists Lc
    iexact Hrq


/-- (antithesis parity B1) **Lending a fresh read context**: a client holding the contexts' authority
takes an unused context `c`'s fresh token for its own deposit (a `RawNode`'s `ReadIndex`), with raft's
trivial read update. `c` joins the used contexts, lent (`rdLent`): the client's predicate for it is
`True` only, since `ReadIndex` deposits a fresh token with any update (a general `Q` would let a read
state of `c` claim `□ Q` of a deposit made at another predicate). -/
theorem api_read_lend (γ : Cluster) (N : Namespace) (U : GSet (List w8)) (c : List w8)
    (E : CoPset) (HE : ↑N ⊆ E) (Hc : c ∉ U) :
    ⊢ clusterInv (GF := GF) γ N -∗ ownReadCtxs γ U ={E}=∗
      ownReadCtxs γ (insert c U) ∗ rdFresh γ.raft c ∗ readAu γ.raft (fun _ => iprop(True)) := by
  iintro #Hci HU
  ihave #Hci' := Hci
  iunfold clusterInv at Hci'
  icases Hci' with ⟨%HNs, #Hcinv, #Hinv, -⟩
  ihave #HrAu := api_readAu_true γ N HNs $$ Hinv
  unfold ownReadCtxs
  icases HU with ⟨%M, HM, %HU⟩
  have HMc : M !! c = none := by
    have h : ¬ c ∈ M := fun h => Hc ((HU c).mpr h)
    cases hM : M !! c with
    | none => rfl
    | some v => exact absurd (show c ∈ M from by show (M.lookup c).isSome = true; rw [hM]; rfl) h
  unfold apiInv apiInvBody
  have Ha := apiN_sub N HE
  iinv Hinv with ⟨%L, %F, %RF, %RL, >HrL, >%Hidx, >Hfull, >Hops, >HF, >#HFok, >#Hcf, >HRF, >#HRk, #HRFok, HRL⟩ Hclose
  cases HRc : RF !! c with
  | some u =>
    ihave #HRk' := HRk
    iunfold rdKeys at HRk'
    ihave #Hk := HRk' $$ %c %(by cases u; exact HRc)
    icases Hk with (#Hk | ⟨-, %γ2, #Hel2⟩)
    · iunfold readKey at Hk
      icases Hk with ⟨%γq', %l0', %Lc, #Hel2, -, -⟩
      icases ghost_map_lookup $$ HM Hel2 with %Hm
      rw [HMc] at Hm; exact absurd Hm (by simp)
    · icases ghost_map_lookup $$ HM Hel2 with %Hm
      rw [HMc] at Hm; exact absurd Hm (by simp)
  | none =>
  cases HLc : RL !! c with
  | some γ2 =>
    iunfold rdLent at HRL
    ihave HRL := (BigSepM.bigSepM_later).1 $$ HRL
    icases (BigSepM.bigSepM_lookup_acc (Φ := fun c γq =>
        iprop(▷ (c ↪[γ.ctxs]□ ((γq, []) : GName × List LogEntry) ∗
          savedPredOwn (GF := GF) γq (DFrac.own 1) (fun (_ : List LogEntry) => iprop(True))))) HLc).1
      $$ HRL with ⟨⟨>#Hel2, -⟩, -⟩
    icases ghost_map_lookup $$ HM Hel2 with %Hm
    rw [HMc] at Hm; exact absurd Hm (by simp)
  | none =>
  imod saved_pred_alloc (fun (_ : List LogEntry) => iprop(True : IProp GF)) (DFrac.own 1)
    DFrac.valid_own_one with ⟨%γq, Hsp⟩
  imod ghost_map_insert_persist c ((γq, []) : GName × List LogEntry) HMc $$ HM with ⟨HM, #Hel⟩
  imod ghost_map_insert c () HRc $$ HRF with ⟨HRF, Hfr⟩
  imod Hclose $$ [HrL Hfull Hops HF HRF HRL Hsp] with -
  · inext
    iexists L, F, GMap.insert c () RF, Std.insert RL c γq
    iframe HrL Hfull Hops HF HFok Hcf HRF
    isplitr
    · ipureintro; exact Hidx
    isplitr
    · unfold rdKeys
      imodintro
      iintro %c' %Hc'
      rcases (GMap.lookup_insert_Some RF c c' () ()).1 Hc' with ⟨rfl, -⟩ | ⟨hne, h⟩
      · iright
        isplitr
        · ipureintro
          exact (GMap.lookup_insert_is_Some RL c c γq).2 (.inl rfl)
        · iexists γq
          iexact Hel
      · ihave #Hk := HRk $$ %c' %h
        icases Hk with (#Hk | ⟨%Hs, %γ3, #Hel3⟩)
        · ileft; iexact Hk
        · iright
          isplitr
          · ipureintro
            exact (GMap.lookup_insert_is_Some RL c c' γq).2 (.inr ⟨hne, Hs⟩)
          · iexists γ3
            iexact Hel3
    isplitr
    · unfold rdFreshOk
      imodintro
      iintro %c' %Hc'
      rcases (GMap.lookup_insert_Some RF c c' () ()).1 Hc' with ⟨rfl, -⟩ | ⟨hne, h⟩
      · iright
        ipureintro
        exact (GMap.lookup_insert_is_Some RL c c γq).2 (.inl rfl)
      · ihave #Hd := HRFok $$ %c' %h
        icases Hd with (#Hd | %Hs)
        · ileft; iexact Hd
        · iright
          ipureintro
          exact (GMap.lookup_insert_is_Some RL c c' γq).2 (.inr ⟨hne, Hs⟩)
    · unfold rdLent
      iapply (BigSepM.bigSepM_insert (Φ := fun c γq =>
        iprop(c ↪[γ.ctxs]□ ((γq, []) : GName × List LogEntry) ∗
          savedPredOwn (GF := GF) γq (DFrac.own 1) (fun (_ : List LogEntry) => iprop(True)))) HLc).2
      iframe Hel Hsp
      iexact HRL
  imodintro
  unfold rdFresh
  iframe Hfr HrAu
  iexists _
  iframe HM
  ipureintro
  intro c'
  rw [GMap.elem_of_insert_set]
  have := GMap.lookup_insert_is_Some M c c' ((γq, []) : GName × List LogEntry)
  change _ ↔ ((<[c := ((γq, []) : GName × List LogEntry)]> M) !! c').isSome = true
  constructor
  · rintro (h | h)
    · subst h; exact this.2 (.inl rfl)
    · by_cases e : c = c'
      · exact this.2 (.inl e)
      · exact this.2 (.inr ⟨e, (HU c').mp h⟩)
  · intro h
    rcases this.1 h with e | ⟨-, h⟩
    · exact .inl e.symm
    · exact .inr ((HU c').mpr h)

end read

/-! ## Conf changes -/

section cc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

omit [GooseInterp] [GooseSemantics] go_gctx in
/-- An entry that is no filler to raft is a requested entry (2026-10-29, stage U5). -/
theorem opsOf_single_nonFiller (t : w64) (ty : w32) (bs : List w8) (Hnf : ¬ Filler ty bs) :
    opsOf [(⟨t, ty, bs⟩ : LogEntry)] = [⟨t, ty, bs⟩] :=
  opsOf_eq_self _ fun e he => by
    simp only [List.mem_singleton] at he; subst he
    exact ⟨fun h => Hnf ⟨h.1, .inl h.2⟩, fun h => Hnf ⟨h.1, .inr h.2⟩⟩

/-- The client's conf-change update, at the bytes raft marshaled, when they are no filler's
(2026-10-29, stage U5: the update's `opsOf` of the entry is then the entry). -/
theorem au_cc_fix (γ : Cluster) (N : Namespace) (ty : w32) (o : ConfChangeIM) (bs : List w8)
    (Hm : MarshalsConfChange (some o) bs) (Hnf : ¬ Filler ty bs) :
    AU <{ ∃∃ (ops : List LogEntry), ownCommittedOps (GF := GF) γ ops }> @ ⊤ \ ↑N, ∅
       <{ ∀∀ (t : w64) (bs' : List w8), ⌜MarshalsConfChange (some o) bs'⌝ ∗
            ownCommittedOps γ (ops ++ opsOf [⟨t, ty, bs'⟩]), COMM True }> ⊢
    AU <{ ∃∃ (ops : List LogEntry), ownCommittedOps (GF := GF) γ ops }> @ ⊤ \ ↑N, ∅
       <{ ∀∀ (t : w64), ownCommittedOps γ (ops ++ [⟨t, ty, bs⟩]), COMM True }> := by
  iintro Hau
  iauintro
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hacc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  icases Hacc with ⟨%ops, Hown, Hucl⟩
  imodintro
  iexists ops
  iframe Hown
  isplit
  · iintro Hown
    icases Hucl with ⟨Hab, -⟩
    iapply Hab $$ Hown
  · iintro %t Hown
    icases Hucl with ⟨-, Hc⟩
    iapply Hc $$ %t %bs [Hown]
    rw [opsOf_single_nonFiller t ty bs Hnf]
    iframe Hown
    ipureintro; exact Hm

end cc

/-! ## Advance, Step, Tick, TransferLeadership -/

section misc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]


end misc

section miscHeap4588
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (open) **A message `node.Step` takes** at the node `id`: raft's (`stepP`), for any node names
of the cluster's (`NodeOk`), given a time receipt (2026-10-29, stage U7: `node.Step` takes it from
a Go step of its own, a `MsgTimeoutNow`'s tick credit; until then the caller's `tickCredit`), and
the message not `nil` (what `node.Step` checks before taking the receipt). (raft-final, 2026-10-29,
U7: a `⊤` update, which mints a `MsgReadIndex`'s read credit from the receipt, `rdPool_mint`; until
then a wand.) -/
def stepIn (γ : Cluster) (_N : Namespace) (id : w64) (ml : Loc) : IProp GF :=
  iprop(⌜ml ≠ null⌝ ∗ ∀ γn : NodeNames, ⌜NodeOk γ γn⌝ -∗ ⧗ 1 ={⊤}=∗ stepP γn id ml)



end miscHeap4588

section misc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
/-- A list without repeats is a permutation of the elements of its set. -/
theorem perm_elements_listToSet' (l : List w64) (h : l.Nodup) :
    l ≡ₚ GMap.elements (GMap.listToSet l) := by
  refine (List.perm_ext_iff_of_nodup h (GMap.NoDup_elements _)).2 ?_
  intro k; rw [GMap.elem_of_elements, GMap.elem_of_list_to_set]


end misc

section miscHeap4605
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **Stepping a sent message** (the draft's `stepIn_intro`). -/
theorem stepIn_intro_impl (γ : Cluster) (N : Namespace) (id : w64) (ml : Loc) (src : w64)
    (st : MsgSt) (c : MsgC) :
    -- (raft-final, 2026-10-29, U7: the design's §2.5; until then also `NetMsgOk` of a message not a
    -- proposal, no transfer request, and a snapshot's index below `2^61`)
    st.msg.To' = id →
    -- (raft-entsize §2, 2026-11-09) the content form (the size fact is for the size law's proof)
    c.model = ⟨st.msg, st.ents, st.snap, st.ctx, []⟩ → c.csUfNil →
    (∀ b, γ.raft.maxData = some b → st.msg.Type' ≠ MsgSnap → msgSizeOk c) →
    sentMsg (GF := GF) γ N src st ∗ snapStepped γ.raft id (decide (st.msg.Type' = MsgSnap)) ∗
      msgPtsCC ml (DFrac.own 1) (DFrac.own 1) true c ∗
      msgCredits γ N st ∗ snapLocalMsg γ id st ∗
      -- (2026-11-12, trace-check implementation step 1: the design's F2) the message's token
      trTokR γ.raft st ⊢
    |==> stepIn γ N id ml := by
  intro Hto Hc Hcs Hcsz
  subst Hto
  iintro ⟨#Hsent, #Hstepped, Hm, Htk, #Hloc, Htr⟩
  icases msgPtsCC_nn $$ Hm with ⟨%Hnn, Hm⟩
  ihave %Hbnd : ⌜st.msg.Type' = MsgSnap →
      ∃ sv, st.snap = some sv ∧ uint.Z sv.Metadata'.Index' < 2 ^ 61⌝ $$ []
  · by_cases Hty : st.msg.Type' = MsgSnap
    · ihave %H := sentMsg_snap_bound γ N src st Hty $$ Hsent
      ipureintro; exact fun _ => H
    · ipureintro; exact fun h => absurd h Hty
  iunfold sentMsg at Hsent
  icases Hsent with ⟨-, #Hraft, #Hlb, -, #Hpool, -, #Hreply, -⟩
  ihave #Hdat := isRaftMsg_dat γ.raft src st $$ Hraft
  ihave #Hraft0 := Hraft
  iunfold isRaftMsg at Hraft
  icases Hraft with ⟨%Hsh, ⟨%a, %Habs, #Hl⟩, -, -, #Hxw, -, %Hnsm, -⟩
  have Hrs : st.resps = [] := Hsh.2.2.2.2.2.2.2
  have Hst : (⟨st.msg, st.ents, st.snap, st.ctx, []⟩ : MsgSt) = st := by
    cases st; simp only at Hrs ⊢; rw [Hrs]
  have Hcm : c.model = st := Hc.trans Hst
  iunfold msgCredits at Htk
  -- the message's abstraction, but a snapshot's
  ihave #Hmsg : □ (∀ ty, ⌜mtypeOf st.msg.Type' = some ty⌝ -∗ ⌜ty ≠ .snap⌝ -∗
      isMessage (GF := GF) γ.raft (absMsg ty st.msg st.ents st.ctx)) $$ []
  · imodintro
    iintro %ty %Hty %Hne
    unfold msgAbs at Habs
    rcases Habs with ⟨Hn, -⟩ | ⟨ty0, Hty0, -, rfl⟩ | ⟨sv, Hs, -, -⟩
    · rw [Hn] at Hty; cases Hty
    · rw [Hty0] at Hty; cases Hty
      simp only [Option.toList_some]
      ihave #Hx := (BigSepL.bigSepL_singleton (Φ := fun _ x => isMessageC (GF := GF) γ.raft x)).1
        $$ Hl
      iapply isMessageC_isMessage $$ Hx
    · rw [Hs] at Hty; cases Hty; exact absurd rfl Hne
  -- (2026-12-01, T2 phase 4b) its F3 (`isRaftMsg`'s last conjunct)
  ihave #Hf3 := isRaftMsg_f3 γ.raft src st $$ Hraft0
  by_cases Hp : st.msg.Type' = MsgProp
  · imodintro
    unfold stepIn
    isplitr; · ipureintro; exact Hnn
    iintro %γn %Hnok -
    obtain ⟨Hγr, -, -⟩ := Hnok
    imodintro
    unfold stepP
    iright
    unfold fwdP
    iexists st
    isplitl [Hm]
    · -- (out_size C3) at its content, with its size (`stepIn_intro`'s premise)
      ihave Hm := msgPtsCC_cap_any ml _ _ (needsCap st.msg) c $$ Hm
      iapply (msgInC_of_CC _ ml _ c st Hcm Hcs (fun hs ht => by
        rw [Hγr] at hs
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs
        exact Hcsz b hb ht)) $$ Hm
    isplitr
    · ipureintro; exact ⟨Hp, Hrs⟩
    isplitr
    · rw [Hγr]
      ihave #H := Hmsg $$ %MsgType.propose %(by rw [Hp]; exact mtypeOf_MsgProp) %(by decide)
      -- a proposal's abstraction does not read its context
      iExactEq H
      rfl
    simp only [stTks, if_pos Hp]
    rw [Hγr]
    iframe Htk
    -- (2026-11-12) the gate: a handed-out proposal's entries are normal
    iapply trTokR_fwd γ.raft st Hp $$ Htr
  · imod msgPtsCC_persist_els $$ Hm with Hm
    have Hnok' : NetMsgOk st.msg.To' st := NetMsgOk.of_shape Hsh rfl Hp
    imodintro
    unfold stepIn
    isplitr; · ipureintro; exact Hnn
    iintro %γn %Hnok Htc
    obtain ⟨Hγr, Hγb, -⟩ := Hnok
    -- the credits: a read request's from the receipt, a `MsgTimeoutNow`'s the receipt itself
    ihave Hcr : |={⊤}=> rdCred γ.raft (if st.msg.Type' = MsgReadIndex then 1 else 0) ∗
        tickCred γ.bud (if st.msg.Type' = MsgTimeoutNow then 1 else 0) $$ [Htc]
    · by_cases Hri : st.msg.Type' = MsgReadIndex
      · have Hnt : st.msg.Type' ≠ MsgTimeoutNow := by
          rw [Hri]; simp [MsgReadIndex, MsgTimeoutNow]
        icases receipt_zero_of 1 $$ Htc with ⟨H0, Htc⟩
        imod rdPool_mint γ N ⊤ CoPset.subseteq_top $$ Hpool Htc with Hrd
        imodintro
        rw [if_pos Hri, if_neg Hnt]
        iframe Hrd
        unfold tickCred; iexact H0
      · imod rdCred_zero_upd (GF := GF) γ.raft with Hrd
        imodintro
        rw [if_neg Hri]
        iframe Hrd
        unfold tickCred
        split
        · iexact Htc
        · icases receipt_zero_of 1 $$ Htc with ⟨H0, -⟩
          iexact H0
    imod Hcr with ⟨Hrd, Htc⟩
    imodintro
    unfold stepP
    ileft
    unfold netP
    ileft
    iexists st
    isplitl [Hm]
    · ihave Hm := msgPtsCC_cap_any ml _ _ (needsCap st.msg) c $$ Hm
      iapply (msgInC_of_CC _ ml _ c st Hcm Hcs (fun hs ht => by
        simp only [Bool.and_eq_true] at hs
        have hs1 := hs.1
        rw [Hγr] at hs1
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs1
        exact Hcsz b hb ht)) $$ Hm
    isplitr
    · ipureintro; exact Hnok'
    rw [Hγr, Hγb]
    isplitr
    · iexact Hxw
    isplitr
    · iexact Hmsg
    isplitr
    · iexact Hf3
    isplitr; · iexact Hreply
    isplitr; · iexact Hstepped
    isplitr
    · imodintro
      iintro %Hty
      unfold msgAbs at Habs
      have Hms : mtypeOf st.msg.Type' = some .snap := by rw [Hty]; exact mtypeOf_MsgSnap
      rcases Habs with ⟨Hn, -⟩ | ⟨ty0, Hty0, Hne0, -⟩ | ⟨sv, -, Hsv, rfl⟩
      · rw [Hn] at Hms; cases Hms
      · rw [Hty0] at Hms; cases Hms; exact absurd rfl Hne0
      obtain ⟨sv', Hsv', Hix⟩ := Hbnd Hty
      rw [Hsv] at Hsv'; cases Hsv'
      iexists sv, sv.Metadata'.ConfState'.lists
      isplitr
      · ipureintro; refine ⟨Hsv, rfl, Hix, ?_⟩
        cases Hc : γ.raft.reNoSnap
        · rfl
        · exact absurd Hty (Hnsm Hc)
      isplitr
      · simp only [Option.toList_some]
        iapply (BigSepL.bigSepL_singleton (Φ := fun _ x => isMessageC (GF := GF) γ.raft x)).1
          $$ Hl
      isplitr
      · iunfold msgDat at Hdat
        iapply Hdat $$ %sv
        ipureintro; exact ⟨Hty, Hsv⟩
      iunfold snapLocalMsg at Hloc
      iapply Hloc $$ %sv %(⟨Hty, Hsv⟩)
    rw [← Hγr, ← Hγb]
    iframe Hlb Hrd Htc
    -- (2026-11-12) the gate: a traced type with its token
    rw [Hγr]
    iapply trTokR_net γ.raft src st Hp $$ Hraft0 Htr



end miscHeap4605

section misc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end misc

end ApiImpl
end EtcdGrove
end Perennial
