/-
**What `v3discovery`'s calls take of the discovery service** (`JoinCluster` and what it calls): the client's calls and
watches are of an etcd KV `γ` (`discCli`), every state of which obeys the discovery data's law (`discLaw`, `Reg.lean`),
which the caller can read (`discReads`) and register in (`discPuts`). Nothing here says that a call succeeds. Lean-first
(discovery, 2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Reg
public import Proof.go_etcd_io.etcd.client.v3.KVWatcher
public import Proof.go_etcd_io.etcd.client.v3.InvClientClose
public import Proof.go_etcd_io.etcd.client.v3.InvClientNew
public import Proof.go_etcd_io.etcd.client.v3.InvOp
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.IDStr
public import Proof.github_com.jonboulle.clockwork.Defs
public import Spec.go_uber_org.zap.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery client
  go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The client `cl` of the KV `γ`** (persistent): its `KV` and `Watcher` are of `γ`, and it can be closed. Unless
`dup`, a write is sent once. -/
def discCli (cl : Loc) (γ : KVNames) (dup : Bool) : IProp GF :=
  iprop((∃ api : Loc, clientF cl go!"KV" ↦□
      interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty) #api ∗ isKvW api γ none dup) ∗
    (∃ w : Loc, clientF cl go!"Watcher" ↦□ GoInterface.ok (watcherIfaceOf w) ∗ kvWatcherW w γ) ∗ clientCloseAt cl)

instance discCli_persistent (cl : Loc) (γ : KVNames) (dup : Bool) : Persistent (discCli (GF := GF) cl γ dup) := by
  unfold discCli; infer_instance

/-- **Every state the KV has been in obeys the law** of the cluster `tok` of `size` members (persistent). -/
def discLaw (γ : KVNames) (tok : GoString) (size : w64) : IProp GF :=
  iprop(□ ∀ σ : KVState, kvPast γ σ ={⊤}=∗ ⌜DiscLaw tok size σ⌝)

instance discLaw_persistent (γ : KVNames) (tok : GoString) (size : w64) :
    Persistent (discLaw (GF := GF) γ tok size) := by
  unfold discLaw; infer_instance

/-- **The caller's read update**: each state read is, after the read, one of the KV's past, at the revision `n` or later. -/
def discReadAU (γ : KVNames) (n : Nat) : IProp GF :=
  iprop(∃ Q : KVState → IProp GF, □ (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
    <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) ∗ □ ∀ σ : KVState, Q σ ={⊤}=∗ kvPast γ σ ∗ ⌜n ≤ σ.rev⌝)

instance discReadAU_persistent (γ : KVNames) (n : Nat) : Persistent (discReadAU (GF := GF) γ n) := by
  unfold discReadAU; infer_instance

/-- **The caller can read the KV** (persistent): it has been in some state, and a read made after the KV was in `σ` sees
`σ`'s revision or a later one. -/
def discReads (γ : KVNames) : IProp GF :=
  iprop((∃ σ : KVState, kvPast γ σ) ∗ □ ∀ σ : KVState, kvPast γ σ ={⊤}=∗ discReadAU γ σ.rev)

instance discReads_persistent (γ : KVNames) : Persistent (discReads (GF := GF) γ) := by
  unfold discReads; infer_instance

/-- `Put(key, v)`, as the server applies it. -/
def regPut (key v : GoString) : KVOp := .put (putKeyOp key v)

/-- **The caller lets this member register `v` at `key`, any number of times** (persistent: `registerSelf` repeats a
`Put` that failed, which may have taken effect, and a member restarted after a crash registers again): the state after
each `Put` is one of the KV's past, so it obeys the law. -/
def discPuts (γ : KVNames) (key v : GoString) : IProp GF :=
  iprop(∃ Q : KVState → IProp GF, □ (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
    <{ etcdKV γ (kvOpStep (regPut key v) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>) ∗
    □ ∀ σ : KVState, Q σ ={⊤}=∗ kvPast γ (kvOpStep (regPut key v) σ))

instance discPuts_persistent (γ : KVNames) (key v : GoString) : Persistent (discPuts (GF := GF) γ key v) := by
  unfold discPuts; infer_instance

/-- **`ms` are the registrations the KV had at its revision `c`**, in creation order (persistent). -/
def regsAt (γ : KVNames) (tok : GoString) (size : w64) (c : Nat) (ms : List memberInfo) : IProp GF :=
  iprop(∃ σ : KVState, kvPast γ σ ∗ ⌜DiscLaw tok size σ ∧ c ≤ σ.rev ∧ IsRegs tok σ c ms⌝)

instance regsAt_persistent (γ : KVNames) (tok : GoString) (size : w64) (c : Nat) (ms : List memberInfo) :
    Persistent (regsAt (GF := GF) γ tok size c ms) := by
  unfold regsAt; infer_instance

/-- The texts of the first `size` registrations, joined by `,`: the `--initial-cluster` of a cluster of `size`. -/
def clusterText (size : w64) (ms : List memberInfo) : GoString :=
  (go!"," : GoString).intercalate ((ms.take (sint.nat size)).map (·.peerURLsMap'))

/-- **What a successful `JoinCluster` returned**: the text of the first `size` registrations, in creation order, of a
state of the KV with at least `size`, among them this member's, `config` at `key`. Every member of the cluster that
succeeds returns the same text (`joined_agree`). -/
def joined (γ : KVNames) (tok : GoString) (size : w64) (key config s : GoString) : IProp GF :=
  iprop(∃ (c : Nat) (ms : List memberInfo), regsAt γ tok size c ms ∗
    ⌜sint.nat size ≤ ms.length ∧ s = clusterText size ms ∧
      ∃ m ∈ ms.take (sint.nat size), m.peerRegKey' = key ∧ m.peerURLsMap' = config⌝)

instance joined_persistent (γ : KVNames) (tok : GoString) (size : w64) (key config s : GoString) :
    Persistent (joined (GF := GF) γ tok size key config s) := by
  unfold joined; infer_instance

omit [GooseSemantics] [GooseInterp] go_gctx hG sem in
/-- Two logs, one a prefix of the other, give the same store and the same events at every revision both have. -/
theorem kvStateOf_agree {L L' : mvcc.Log} (h : L <+: L') (lt lt' : LeaseTable) (r : Nat) (h0 : 0 < r)
    (hr : r ≤ L.length - 1) : ((kvStateOf L lt).at r).kvs = ((kvStateOf L' lt').at r).kvs ∧
      (kvStateOf L lt).revEvents r = (kvStateOf L' lt').revEvents r := by
  have hle := h.length_le
  have hst : ∀ r, r < L.length → mvcc.stateAt L r = mvcc.stateAt L' r := by
    intro r hr
    obtain ⟨t, rfl⟩ := h
    unfold mvcc.stateAt
    rw [List.take_append_of_le_length (by omega)]
  constructor
  · rw [kvStateOf_at_kvs L r hr, kvStateOf_at_kvs L' r (by omega), hst r (by omega)]
  · rw [revEvents_kvStateOf L r h0 hr, revEvents_kvStateOf L' r h0 (by omega), hst (r - 1) (by omega)]
    obtain ⟨t, rfl⟩ := h
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]

/-- Two states of the KV's past have the same store and the same events at every revision both have. -/
theorem past_agree (γ : KVNames) (σ1 σ2 : KVState) :
    kvPast (GF := GF) γ σ1 ∗ kvPast γ σ2 ⊢ ⌜∀ r, 0 < r → r ≤ σ1.rev → r ≤ σ2.rev →
      (σ1.at r).kvs = (σ2.at r).kvs ∧ σ1.revEvents r = σ2.revEvents r⌝ := by
  unfold kvPast kvPastLog
  iintro ⟨⟨%l1, %lt1, ⟨%L1, H1, %h1⟩, %hs1⟩, ⟨%l2, %lt2, ⟨%L2, H2, %h2⟩, %hs2⟩⟩
  ihave %hc := mono_list_lb_valid _ L1 L2 $$ H1 H2
  ipureintro
  subst hs1 hs2 h1 h2
  intro r h0 hr1 hr2
  rw [kvStateOf_rev] at hr1 hr2
  rcases hc with hc | hc
  · exact kvStateOf_agree (kvModel_prefix γ _ _ hc) _ _ r h0 hr1
  · obtain ⟨a, b⟩ := kvStateOf_agree (kvModel_prefix γ _ _ hc) lt2 lt1 r h0 hr2
    exact ⟨a.symm, b.symm⟩

end defs

end v3discovery
end EtcdGrove
end Perennial
