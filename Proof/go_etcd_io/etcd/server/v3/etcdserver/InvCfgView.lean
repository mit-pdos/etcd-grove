/-
**The driver's configuration view at the server** (D43 M3, 2026-10-25; `notes/membership-plan.md`,
M3; 2026-10-27, branch `server-port`: over raft's node API, `nodeConfig`; 2026-10-30, the repair:
raft's one mode, the old dynamic one, its conf entries decided by the server's rule `srvRule`
through the cluster's `confPolicy`, D3: the membership static after boot). The application owns its
view of the configuration (`nodeConfig n γ N v`: the
position past the last applied conf entry and the membership) and applies every conf entry of the
committed log handed out, in order, before `Advance` (`node.Advance.spec`). At the server
the view is the raft loop's while it drives raft and the apply thread's while it applies a batch
with a conf entry (`raftNode.start` hands it over with the `toApply`; the second `notifyc` send
gives it back, `NotifyC.lean`).

- `srvRule c0 boot`: the server's rule (the cluster's `ConfRule`, `confPolicy`; until the repair
  the dynamic mode's decoder `srvDec`), a `ConfChange`
  entry's bytes as `pbutil.MustUnmarshal` reads them (`ccDecodeV1`), the change as
  `applyConfChange` hands it to raft after the log before it (D43 M5d: `ccRaftEff`, `NodeId` `0`
  when it does not validate).
- `srvCfgView γs n pre L`: the view after the committed log `pre ++ L`, every conf entry of it
  applied, the membership a simple one of the cluster's voters less the members a `RemoveNode` of
  the log removed (D43 M5d).
- `raftApplyCC γs n nd`: the node API's `node.ApplyConfChange.spec`, as the server calls
  it (`applyConfChange`); `srvRaftNodeCC s γs n` the server's node meeting it.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NotifyC

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- A committed log from index `1`, as the server's records: each entry at its position. -/
def withIdx (l : List LogEntry) : List EntryModel :=
  l.mapIdx fun i x => ⟨x.term, W64 ((i : Int) + 1), x.type, x.data⟩

/-- A log consecutive from index `1` is its entries at their positions. -/
theorem withIdx_toLE (D : List EntryModel) (h : srvIdxOkW (W64 0) D) :
    withIdx (D.map EntryModel.toLE) = D := by
  apply List.ext_getElem?
  intro n
  unfold withIdx
  rw [List.getElem?_mapIdx, List.getElem?_map]
  cases hD : D[n]? with
  | none => rfl
  | some m =>
    simp only [Option.map_some]
    have hi := (h n m hD).1
    have hn : n < D.length := (List.getElem?_eq_some_iff.1 hD).1
    have : m.index = W64 ((n : Int) + 1) := by
      simp at hi
      word
    cases m
    simp only [EntryModel.toLE] at this ⊢
    rw [this]

/-- **The server's conf-change rule** (the cluster's `confPolicy` rule; D43 M5d: aware of the log
before the entry; 2026-10-30, the repair: raft's `ConfRule`, until then the dynamic mode's decoder
`srvDec`, the same function, the membership unread): a `ConfChange` entry's change as
`applyConfChange` hands it to raft: the change if it validates against the member buckets the log
before it leaves (`restModel` from the start's consistent index `c0` and the boot log `boot`), else
with `NodeId` `0` (`ccRaftEff`); skipped (`none`) for any other entry (the server proposes no
`ConfChangeV2`; raft's own, an empty one to leave a joint configuration, never comes:
`srv_committed_noV2`). -/
def srvRule (c0 : w64) (boot : List EntryM) : ConfRule := fun pre _m e =>
  if e.type = W32 1 then
    (ccDecodeV1 e.data).map (fun m =>
      .v1 (membership.ccRaftEff (restModel c0 boot (withIdx pre)).bk m))
  else none

/-- (2026-10-30, the repair; D3) **The server's rule keeps the voters' membership** (`srvClusterOk`'s
`srvRuleKeeps`): an `AddNode` of a voter, or with `NodeId` `0`, leaves a valid simple membership as
it is (`Membership.applyChange_addVoter`/`_nodeZero`). -/
theorem srvRule_keeps (c0 : w64) (boot : List EntryM) (cfg : GSet w64)
    (hv : (Membership.simple cfg).Valid) : srvRuleKeeps (srvRule c0 boot) cfg := by
  intro pre e
  refine ⟨fun ht hok o ho => ?_, fun ht => by unfold srvRule; simp only [ht, ↓reduceIte]⟩
  unfold srvRule at ho
  simp only [ht, ↓reduceIte] at ho
  cases hd : ccDecodeV1 e.data with
  | none => rw [hd] at ho; cases ho
  | some m =>
    rw [hd] at ho
    simp only [Option.map_some, Option.some.injEq] at ho
    subst ho
    obtain ⟨hty, hin, -⟩ := hok m hd
    unfold membership.ccRaftEff
    split
    · exact Membership.applyChange_addVoter cfg m hty hin hv
    · exact Membership.applyChange_nodeZero cfg _ rfl hv

/-- The log `D` has a `RemoveNode` of `x` (a `ConfChange` entry). -/
def RemovedIn (D : List EntryModel) (x : w64) : Prop :=
  ∃ (p : Nat) (e : EntryModel) (cc : ConfChangeM), D[p]? = some e ∧ e.typ = W32 1 ∧
    ccDecodeV1 e.data = some cc ∧ cc.type = W32 1 ∧ cc.nodeId = x

theorem RemovedIn_snoc {D : List EntryModel} {x : w64} (h : RemovedIn D x) (m : EntryModel) :
    RemovedIn (D ++ [m]) x := by
  obtain ⟨p, e, cc, hp, h1, h2, h3, h4⟩ := h
  exact ⟨p, e, cc, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hp).1]; exact hp,
    h1, h2, h3, h4⟩

/-- **The dynamic mode's positional policy on a log `D`** (D43 M5d, the user's decision): every
conf entry decodes to an `AddNode` at a position below the boot log's length `nb` (the boot
entries) or a `RemoveNode` at or after it, never of the local member `lid`. -/
def srvDynPol (nb : Nat) (lid : w64) (D : List EntryModel) : Prop :=
  ∀ (p : Nat) (e : EntryModel) (cc : ConfChangeM), D[p]? = some e → e.typ ≠ W32 0 →
    ccDecodeV1 e.data = some cc →
    (cc.type = W32 0 → p < nb) ∧ (cc.type = W32 1 → nb ≤ p ∧ cc.nodeId ≠ lid)

theorem gset_elem_delete (W : GSet w64) (y x : w64) :
    x ∈ (GMap.delete y W : GSet w64) ↔ x ≠ y ∧ x ∈ W := by
  rw [GMap.elem_of_gset, GMap.elem_of_gset]
  by_cases h : y = x
  · subst h; rw [GMap.lookup_delete]; simp
  · rw [GMap.lookup_delete_ne _ h]
    exact ⟨fun h' => ⟨fun e => h e.symm, h'⟩, fun h' => h'.2⟩

theorem gset_size_delete_le (W : GSet w64) (y : w64) :
    GMap.size (GMap.delete y W : GSet w64) ≤ GMap.size W := by
  rw [GMap.map_size_delete]; split <;> omega

/-- **The node API's `ApplyConfChange`'s premise, at the rule `r`** (2026-10-30, the repair:
`node.ApplyConfChange.spec`'s, the decision `apply o'` the rule's, `confPolicy_decide`; until then
the dynamic spec's at a decoder, `srvDynCCPre`): the change of the conf entry `e` at position `k`
of the committed log `l`, at or past the view, as the rule decides it at the log before it and the
view's membership, or `o`, its effect on the view's membership `m'`. (2026-11-24, raft's option D:
until then also no conf entry between the view and `k`, for raft's `skippedIn`; raft now takes the
membership at `k`, `confAt`, which the server's static membership gives at every committed index,
`srv_confAt_simple`, so the conf entries a restart's replay skips may lie between.) -/
def srvCCPre (r : ConfRule) (l : List LogEntry) (v : ConfigView)
    (o : ConfChangeIM) (k : Nat) (e : LogEntry) (m' : Membership) : Prop :=
  v.applied ≤ k ∧ l[k]? = some e ∧ e.isConfChange ∧
  ∃ o', r (l.take k) v.membership e = some o' ∧ Membership.applyChange o' v.membership = some m' ∧
    Membership.applyChange o v.membership = some m' ∧ m'.autoLeave = false

/-- (invariant **I-N**; member-start lead 24a, 2026-12-13) **The voters' bounds**: no voter `0`, fewer than `2 ^ 62` of
them. Constant; what the node's view row keeps of the old `srvCfgOk` (the view's membership the voters, false at a
restart inside the bootstrap batch: raft's boot-pending view), which `simple_bootStep` takes to keep the applied
members' membership valid and a new member's id non-zero. -/
def srvCfgBnd (V : GSet w64) : Prop :=
  W64 0 ∉ V ∧ GMap.size V < 2 ^ 62

/-- (I-N; member-start lead 24a, 2026-12-13) **A conf entry at position `n` on the applied members' membership**
(`srvMemIds_rlog`'s closed form, `W = vs.take (max k0 n)`): the change etcd hands raft (`ccRaftEff` on the buckets
`bk`), an `AddNode` of a voter (`ccApplyOk`), moves `simple W` to `simple (vs.take (max k0 (n + 1)))`. Inside the
batch, at a boot position (`vs[n]`, validated: handed as it is), the next boot voter, added when new (`k0 ≤ n`, a
restart's recovered prefix, `k0 = 0` included) or already a member (`n < k0`); past the batch the voters, kept. -/
theorem simple_bootStep (vs : List w64) (k0 n : Nat) (bk : GMap GoString backend.BktData) (cm : ConfChangeM)
    (Hcm : ccApplyOk (GMap.listToSet vs) cm) (Hbnd : srvCfgBnd (GMap.listToSet vs))
    (Hnext : ∀ x, vs[n]? = some x → cm.nodeId = x ∧ membership.ccValidOn bk cm = true) :
    Membership.applyChange (.v1 (membership.ccRaftEff bk cm))
        (Membership.simple (GMap.listToSet (vs.take (max k0 n)))) =
      some (Membership.simple (GMap.listToSet (vs.take (max k0 (n + 1))))) := by
  obtain ⟨hct, hcin, -⟩ := Hcm
  obtain ⟨h0, hsz⟩ := Hbnd
  have hsubT : ∀ j, (GMap.listToSet (vs.take j) : GSet w64) ⊆ GMap.listToSet vs := fun j =>
    (GMap.elem_of_subseteq _ _).2 fun x hx => by
      rw [GMap.elem_of_list_to_set] at hx ⊢; exact List.mem_of_mem_take hx
  have hvalid : ∀ S : GSet w64, S ⊆ GMap.listToSet vs → cm.nodeId ∈ S → (Membership.simple S).Valid :=
    fun S hS hin => Membership.simple_valid _ (fun he => by rw [he] at hin; exact GMap.not_elem_of_empty _ hin)
      (fun h => h0 ((GMap.elem_of_subseteq _ _).1 hS _ h))
      (Nat.lt_of_le_of_lt (GMap.subseteq_size hS) hsz)
  cases hn : vs[n]? with
  | none =>
    have hle : vs.length ≤ n := List.getElem?_eq_none_iff.1 hn
    rw [List.take_of_length_le (by omega : vs.length ≤ max k0 n),
      List.take_of_length_le (by omega : vs.length ≤ max k0 (n + 1))]
    have hv := hvalid _ ((GMap.elem_of_subseteq _ _).2 fun _ h => h) hcin
    unfold membership.ccRaftEff
    split
    · exact Membership.applyChange_addVoter _ cm hct hcin hv
    · exact Membership.applyChange_nodeZero _ _ rfl hv
  | some y =>
    obtain ⟨hid, hval⟩ := Hnext y hn
    have heff : membership.ccRaftEff bk cm = cm := by unfold membership.ccRaftEff; rw [if_pos hval]
    rw [heff]
    have hlt : n < vs.length := (List.getElem?_eq_some_iff.1 hn).1
    have hmemI : ∀ (W : GSet w64) (x : w64),
        x ∈ (<[cm.nodeId := ()]> W : GSet w64) ↔ x = cm.nodeId ∨ x ∈ W :=
      fun W x => GMap.elem_of_insert_set x cm.nodeId W
    have hW' : (GMap.listToSet (vs.take (max k0 (n + 1))) : GSet w64) =
        <[cm.nodeId := ()]> (GMap.listToSet (vs.take (max k0 n))) := by
      apply GMap.set_eq; intro x
      rw [hmemI, GMap.elem_of_list_to_set, GMap.elem_of_list_to_set]
      by_cases hk : n < k0
      · rw [Nat.max_eq_left (by omega : n + 1 ≤ k0), Nat.max_eq_left (by omega : n ≤ k0)]
        refine ⟨Or.inr, ?_⟩
        rintro (rfl | h)
        · rw [hid]
          have : (vs.take k0)[n]? = some y := by rw [List.getElem?_take_of_lt hk]; exact hn
          exact List.mem_of_getElem? this
        · exact h
      · rw [Nat.max_eq_right (by omega : k0 ≤ n + 1), Nat.max_eq_right (by omega : k0 ≤ n),
          List.take_add_one, hn, List.mem_append, hid]
        simp only [Option.toList_some, List.mem_singleton]
        exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩
    rw [hW']
    by_cases hin : cm.nodeId ∈ (GMap.listToSet (vs.take (max k0 n)) : GSet w64)
    · have heq : (<[cm.nodeId := ()]> (GMap.listToSet (vs.take (max k0 n))) : GSet w64) =
          GMap.listToSet (vs.take (max k0 n)) :=
        GMap.set_eq fun x => by rw [hmemI]; exact ⟨fun h => h.elim (fun e => e ▸ hin) id, Or.inr⟩
      rw [heq]
      exact Membership.applyChange_addVoter _ cm hct hin (hvalid _ (hsubT _) hin)
    · have hsub : (<[cm.nodeId := ()]> (GMap.listToSet (vs.take (max k0 n))) : GSet w64) ⊆ GMap.listToSet vs :=
        (GMap.elem_of_subseteq _ _).2 fun x hx => by
          rcases (hmemI _ x).1 hx with rfl | h
          · exact hcin
          · exact (GMap.elem_of_subseteq _ _).1 (hsubT _) x h
      exact Membership.applyChange_addNew _ cm hct (fun h => h0 (h ▸ hcin))
        (Nat.lt_of_le_of_lt (GMap.subseteq_size hsub) hsz)
end pure

section memIds
variable [GooseExts]

/-! ### The applied members' membership (invariant I-N; member-start lead 11, 2026-12-12)

One membership in every phase: raft's view, `ep.confState` and the backend hooks' conf state at the applied log are
the simple membership of the applied members' ids (`srvMemIds`): the recovered boot prefix's inside the bootstrap
batch at a restart, the voters after it. It replaces the three "all voters" rows (`srvCfgOk`'s view row,
`epCsVoters`, `applyConfChange`'s), which a restart inside the bootstrap batch refutes. -/

/-- (invariant **I-N**; member-start lead 11, 2026-12-12, ledger "one membership row") **The applied members' ids**
after the applied log `D` (the full log, `pre ++ L`), from the first `k0` boot members: the keys of the rest model's
in-memory members (`restModelAt`). Inside the bootstrap batch at a restart (`k0 < bootLen`: `Recover`'s members at
the backend's index) the first `max k0 |D|` boot members' ids (`restModelAt_window`); past it the voters
(`srvMemOk`). -/
def srvMemIds (c0 : w64) (boot : List EntryM) (k0 : Nat) (D : List EntryModel) : GSet w64 :=
  GMap.domSet (restModelAt c0 boot k0 D).mem

theorem srvMemIds_elem (c0 : w64) (boot : List EntryM) (k0 : Nat) (D : List EntryModel) (x : w64) :
    x ∈ srvMemIds c0 boot k0 D ↔ ((restModelAt c0 boot k0 D).mem !! x).isSome = true :=
  (GMap.elem_of_dom' _ x).trans (GMap.mem_iff _ x)

/-- (I-N) A normal entry keeps the applied members' ids. -/
theorem srvMemIds_snoc_normal (c0 : w64) (boot : List EntryM) (k0 : Nat) (D : List EntryModel)
    (m : EntryModel) (ht : m.typ = W32 0) :
    srvMemIds c0 boot k0 (D ++ [m]) = srvMemIds c0 boot k0 D := by
  apply GMap.set_eq
  intro x
  rw [srvMemIds_elem, srvMemIds_elem, restModelAt_append, restEntry_normal_memKeys _ _ _ ht]

/-- (I-N) **A conf entry applied with `v3`** (above `c0`) whose change is an `AddNode`: a validated one adds its
node to the applied members' ids, an invalid one keeps them. -/
theorem srvMemIds_snoc_cc (c0 : w64) (boot : List EntryM) (k0 : Nat) (D : List EntryModel)
    (m : EntryModel) (cm : ConfChangeM) (ht : m.typ ≠ W32 0) (hdec : ccDecodeV1 m.data = some cm)
    (hv3 : uint.Z c0 < uint.Z m.index) (hct : cm.type = W32 0)
    (hadd : membership.ccValidOn (restModelAt c0 boot k0 D).bk cm = true →
      membership.ccIsPromote cm.context = false) :
    srvMemIds c0 boot k0 (D ++ [m]) =
      if membership.ccValidOn (restModelAt c0 boot k0 D).bk cm = true then
        (<[cm.nodeId := ()]> (srvMemIds c0 boot k0 D) : GSet w64)
      else srvMemIds c0 boot k0 D := by
  have hr : restModelAt c0 boot k0 (D ++ [m]) = ccRest true cm (restModelAt c0 boot k0 D) := by
    rw [restModelAt_append]
    unfold restEntry
    rw [if_neg ht, hdec]
    simp only [decide_eq_true hv3]
  apply GMap.set_eq
  intro x
  rw [srvMemIds_elem, hr]
  unfold ccRest
  by_cases hv : membership.ccValidOn (restModelAt c0 boot k0 D).bk cm = true
  · rw [if_pos ⟨rfl, hv⟩, if_pos ⟨Or.inl hct, Or.inl (hadd hv)⟩, if_pos hv, apply.RestM.putIn_mem]
    simp only
    show _ ↔ ((<[cm.nodeId := ()]> (srvMemIds c0 boot k0 D) : GSet w64) !! x).isSome = true
    by_cases hkk : cm.nodeId = x
    · subst hkk; rw [GMap.lookup_insert, GMap.lookup_insert]; rfl
    · rw [GMap.lookup_insert_ne _ _ hkk, GMap.lookup_insert_ne _ _ hkk]
      exact (srvMemIds_elem c0 boot k0 D x).symm
  · rw [if_neg (fun h => hv h.2), if_neg hv]
    exact (srvMemIds_elem c0 boot k0 D x).symm

/-- (I-N; member-start lead 13) **A conf entry adding a node already among the applied members keeps their ids**
(at any `c0`: replayed or applied, valid or not). -/
theorem srvMemIds_snoc_ccIn (c0 : w64) (boot : List EntryM) (k0 : Nat) (D : List EntryModel)
    (m : EntryModel) (cm : ConfChangeM) (ht : m.typ ≠ W32 0) (hdec : ccDecodeV1 m.data = some cm)
    (hct : cm.type = W32 0) (hin : cm.nodeId ∈ srvMemIds c0 boot k0 D) :
    srvMemIds c0 boot k0 (D ++ [m]) = srvMemIds c0 boot k0 D := by
  have hr : restModelAt c0 boot k0 (D ++ [m]) =
      ccRest (decide (uint.Z c0 < uint.Z m.index)) cm (restModelAt c0 boot k0 D) := by
    rw [restModelAt_append]
    unfold restEntry
    simp only [if_neg ht, hdec]
  have hin' := (srvMemIds_elem c0 boot k0 D cm.nodeId).1 hin
  apply GMap.set_eq
  intro x
  rw [srvMemIds_elem, srvMemIds_elem, hr]
  unfold ccRest
  by_cases hv : (decide (uint.Z c0 < uint.Z m.index) = true ∧
      membership.ccValidOn (restModelAt c0 boot k0 D).bk cm = true)
  · rw [if_pos hv, if_pos ⟨Or.inl hct, Or.inr hin'⟩, apply.RestM.putIn_mem]
    simp only
    by_cases hkk : cm.nodeId = x
    · subst hkk
      rw [GMap.lookup_insert]
      exact ⟨fun _ => hin', fun _ => rfl⟩
    · rw [GMap.lookup_insert_ne _ _ hkk]
  · rw [if_neg hv]

/-- (invariant **I-N**; member-start lead 11, 2026-12-12) **The view's membership row**: after the applied log `D`
(the full log), the view's index within it and its membership the simple membership of the applied members' ids
(`srvMemIds`), from the first `k0` boot members. One statement at a first start (`k0` the boot log's length: the
voters), at a restart inside the bootstrap batch (the recovered prefix, raft's boot-pending view, `bootPend`) and
after it (the voters). To replace `srvCfgOk`'s `v.membership = Membership.simple V`. -/
def srvCfgOkN (c0 : w64) (boot : List EntryM) (k0 : Nat) (D : List EntryModel) (v : ConfigView) : Prop :=
  v.applied ≤ D.length ∧ v.membership = Membership.simple (srvMemIds c0 boot k0 D)

/-- (I-N) A normal entry keeps the row. -/
theorem srvCfgOkN_snoc_normal {c0 : w64} {boot : List EntryM} {k0 : Nat} {D : List EntryModel}
    {v : ConfigView} (h : srvCfgOkN c0 boot k0 D v) (m : EntryModel) (ht : m.typ = W32 0) :
    srvCfgOkN c0 boot k0 (D ++ [m]) v := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by simp; omega, by rw [srvMemIds_snoc_normal c0 boot k0 D m ht]; exact h2⟩

end memIds

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- (I-N) **A conf entry of the server's, applied with `v3`, at the row** (`srvCfgOk_ccS` at the applied members):
the entry `m` after `D`, a `ConfChange` decoding to an `AddNode` of a node other than `0`, meets the node API's
premise for the change etcd hands raft (`ccRaftEff`: the change, or it at the node `0` when it does not validate),
and the view after it is the row's at `D ++ [m]`. The membership before is valid unless the change adds a new
member (a restart at the backend index `0`: no member before the first boot entry). -/
theorem srvCfgOkN_ccS {c0 : w64} {boot : List EntryM} {k0 : Nat} {D : List EntryModel} {v : ConfigView}
    (h : srvCfgOkN c0 boot k0 D v) (m : EntryModel) (rest : List EntryModel) (cm : ConfChangeM)
    (Hty : m.typ = W32 1) (Hdec : ccDecodeV1 m.data = some cm) (Hv3 : uint.Z c0 < uint.Z m.index)
    (Hct : cm.type = W32 0)
    (Hadd : membership.ccValidOn (restModelAt c0 boot k0 D).bk cm = true →
      membership.ccIsPromote cm.context = false) (Hx0 : cm.nodeId ≠ W64 0)
    (Hsz : GMap.size (<[cm.nodeId := ()]> (srvMemIds c0 boot k0 D) : GSet w64) < 2 ^ 62)
    (Hbk : (restModelAt c0 boot k0 D).bk = (restModel c0 boot D).bk)
    (Hval : (membership.ccValidOn (restModel c0 boot D).bk cm = true ∧ cm.nodeId ∉ srvMemIds c0 boot k0 D) ∨
      (Membership.simple (srvMemIds c0 boot k0 D)).Valid)
    (Hwi : withIdx (D.map EntryModel.toLE) = D) :
    srvCCPre (srvRule c0 boot) ((D ++ m :: rest).map EntryModel.toLE) v
        (.v1 (membership.ccRaftEff (restModel c0 boot D).bk cm)) D.length m.toLE
        (Membership.simple (srvMemIds c0 boot k0 (D ++ [m]))) ∧
      srvCfgOkN c0 boot k0 (D ++ [m]) ⟨D.length + 1, Membership.simple (srvMemIds c0 boot k0 (D ++ [m]))⟩ := by
  obtain ⟨h1, hrow⟩ := h
  generalize hW : srvMemIds c0 boot k0 D = W at Hsz Hval hrow
  have ht0 : m.typ ≠ W32 0 := by rw [Hty]; decide
  have hids := srvMemIds_snoc_cc c0 boot k0 D m cm ht0 Hdec Hv3 Hct Hadd
  rw [hW, Hbk] at hids
  generalize heff : membership.ccRaftEff (restModel c0 boot D).bk cm = eff
  have hs : Membership.applyChange (.v1 eff) (Membership.simple W) =
      some (Membership.simple (srvMemIds c0 boot k0 (D ++ [m]))) := by
    rw [← heff, hids]
    unfold membership.ccRaftEff
    by_cases hv : membership.ccValidOn (restModel c0 boot D).bk cm = true
    · rw [if_pos hv, if_pos hv]
      by_cases hin : cm.nodeId ∈ W
      · have hval : (Membership.simple W).Valid := by
          rcases Hval with ⟨-, hn⟩ | hval
          · exact absurd hin hn
          · exact hval
        have heq : (<[cm.nodeId := ()]> W : GSet w64) = W := by
          apply GMap.set_eq; intro x
          show ((<[cm.nodeId := ()]> W : GSet w64) !! x).isSome = true ↔ (W !! x).isSome = true
          by_cases hkk : cm.nodeId = x
          · subst hkk; rw [GMap.lookup_insert]; exact ⟨fun _ => hin, fun _ => rfl⟩
          · rw [GMap.lookup_insert_ne _ _ hkk]
        rw [heq]
        exact Membership.applyChange_addVoter W cm Hct hin hval
      · exact Membership.applyChange_addNew W cm Hct Hx0 Hsz
    · rw [if_neg hv, if_neg hv]
      have hval : (Membership.simple W).Valid := by
        rcases Hval with ⟨hv', -⟩ | hval
        · exact absurd hv' hv
        · exact hval
      exact Membership.applyChange_nodeZero W _ rfl hval
  rw [← hrow] at hs
  have hk : ((D ++ m :: rest).map EntryModel.toLE)[D.length]? = some m.toLE := by
    rw [List.map_append, List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]; rfl
  have htake : ((D ++ m :: rest).map EntryModel.toLE).take D.length = D.map EntryModel.toLE := by
    rw [List.map_append, List.take_left' (by simp)]
  have hdec : srvRule c0 boot (((D ++ m :: rest).map EntryModel.toLE).take D.length)
      v.membership m.toLE = some (.v1 eff) := by
    rw [htake]
    unfold srvRule
    simp only [EntryModel.toLE, Hty, ↓reduceIte, Hdec, Option.map_some, Hwi, heff]
  exact ⟨⟨h1, hk, .inl Hty, ⟨_, hdec, hs, hs, rfl⟩⟩, ⟨by simp, rfl⟩⟩

/-- (invariant **I-N**; member-start lead 14, 2026-12-12, ledger "B3/C1") **What raft's boot-pending `ApplyConfChange`
needs of a conf change at position `k`** (`node.ApplyConfChange.boot_pending`), pure facts of the server's: the
cluster's rule decides the change `cm` handed raft at `k` whatever the membership (the server's rule reads none,
`srvRule`); the view covers the first `k` bootstrap voters `vs` (its membership the applied members', `srvCfgOkN`, which
hold them: `restModelAt_window`); at a bootstrap position the change is that voter's `AddNode` (the boot entry, which
validates on the buckets after the boot prefix, `bootFold_at`). True at every view; at a boot-pending one they are
what the node API's law takes. -/
def srvCCBoot (r : ConfRule) (vs : List w64) (l : List LogEntry) (v : ConfigView) (k : Nat) (e : LogEntry)
    (cm : ConfChangeM) : Prop :=
  (∀ M, r (l.take k) M e = some (.v1 cm)) ∧ (∀ x ∈ vs.take k, x ∈ v.membership.voters) ∧
    (∀ x, vs[k]? = some x → cm.type = W32 0 ∧ cm.nodeId = x)

/-- (I-N; member-start lead 14) **The server's rule at a conf entry after `D`**, at any membership (`srvRule` reads
none): the change `ccRaftEff` of the entry's, on the buckets after `D`. -/
theorem srvRule_cc_at (c0 : w64) (boot : List EntryM) (D : List EntryModel) (m : EntryModel)
    (rest : List EntryModel) (cm : ConfChangeM) (Hty : m.typ = W32 1) (Hdec : ccDecodeV1 m.data = some cm)
    (Hwi : withIdx (D.map EntryModel.toLE) = D) (M : Membership) :
    srvRule c0 boot (((D ++ m :: rest).map EntryModel.toLE).take D.length) M m.toLE =
      some (.v1 (membership.ccRaftEff (restModel c0 boot D).bk cm)) := by
  have htake : ((D ++ m :: rest).map EntryModel.toLE).take D.length = D.map EntryModel.toLE := by
    rw [List.map_append, List.take_left' (by simp)]
  rw [htake]
  unfold srvRule
  simp only [EntryModel.toLE, Hty, ↓reduceIte, Hdec, Option.map_some, Hwi]

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The driver's view after the committed log `pre ++ L`** (see the file
header): the node API's `nodeConfig` of the node `n`, the voters' bounds (`srvCfgBnd`) and (I-N, member-start lead 13,
2026-12-12) the membership row `srvCfgOkN` at the applied members' ids from the generation's `k0` boot members, one
row in every phase (member-start lead 24a, 2026-12-13: until then also `srvCfgOk`, the view at the voters, false at a
restart inside the bootstrap batch). -/
def srvCfgView (γs : ServerRaftNames) (k0 : Nat) (n : NodeH) (pre L : List EntryModel) : IProp GF :=
  letI := srvStor (GF := GF) γs.raft
  iprop(∃ v : ConfigView, nodeConfig n γs.raft.cl srvClusterN v ∗
    ⌜srvCfgBnd γs.raft.cfg ∧ srvCfgOkN (W64 0) γs.raft.boot k0 (pre ++ L) v⌝)

/-- **The node API's `ApplyConfChange`, as the server calls it** (persistent; `node.ApplyConfChange.spec`
of the node `n`; 2026-10-30, the repair: raft's one mode, the decision the cluster's rule's,
`confPolicy_decide`, and the conf entries between the view and `k` skipped, `skippedIn_noConf`;
until then the dynamic mode's `raftApplyCCDyn`): of a v1 change, read-only, the next conf entry's
at position `k` of the committed log `l` delivered (`srvCCPre`, at the cluster's rule), with the
driver's view and a share of the node's running token (the apply side's half, `dvRun`, which
refutes raft's stopped answer, `nodeRunning_stopped`: etcd stops raft only after the scheduler is
drained), it returns the new `*ConfState`, owned, of the membership `m'`, and the view at
`⟨k + 1, m'⟩`. (I-N, member-start lead 14, 2026-12-12: until then with the view's row `v.membership = Membership.simple
γs.raft.cfg` before and after, which a restart inside the bootstrap batch refutes) With the server's facts
`srvCCBoot` (the rule's change, the bootstrap voters covered, the next one's `AddNode`): at a boot-pending view raft's
law `node.ApplyConfChange.boot_pending`; the membership after is `m'`, which `srvCCPre` determines. -/
def raftApplyCC (γs : ServerRaftNames) (n : NodeH) (nd : GoInterface) : IProp GF :=
  letI := srvStor (GF := GF) γs.raft
  iprop(∃ ni : GoInterfaceOk, ⌜nd = GoInterface.ok ni⌝ ∗
    □ (∀ (c : GoInterface) (cm : ConfChangeM) (l : List LogEntry) (v : ConfigView)
        (k : Nat) (e : LogEntry) (m' : Membership) (q : Qp),
      ⌜srvCCPre γs.raft.rule l v (.v1 cm) k e m'⌝ -∗
      ⌜srvCCBoot γs.raft.rule γs.raft.vs l v k e cm⌝ -∗
      {{ ownConfChangeI c DFrac.discard (some (.v1 cm)) ∗
          nodeConfig n γs.raft.cl srvClusterN v ∗
          deliveredLogLb n γs.raft.cl srvClusterN l ∗ nodeRunning n γs.raft.cl srvClusterN q }}
        (App (Val #(methods ni.ty go!"ApplyConfChange" ni.v)) (Val #c))
      {{ (csp : Loc), RET #csp; (∃ cs : ConfStateM, csPts csp (DFrac.own 1) cs true ∗
            ⌜confStateIs cs m'⌝) ∗
          nodeConfig n γs.raft.cl srvClusterN ⟨k + 1, m'⟩ ∗
          nodeRunning n γs.raft.cl srvClusterN q }}))

instance raftApplyCC_persistent (γs : ServerRaftNames) (n : NodeH) (nd : GoInterface) :
    Persistent (raftApplyCC (GF := GF) γs n nd) := by
  unfold raftApplyCC; infer_instance

end defs

section addr
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The server `s`'s raft node, for its conf changes** (persistent; 2026-10-30, the repair: until
then `srvRaftNodeDyn`, in a dynamic cluster): `s.r`'s `Node` (the node `n`) meets `raftApplyCC`. -/
def srvRaftNodeCC (s : Loc) (γs : ServerRaftNames) (n : NodeH) : IProp GF :=
  iprop(∃ nd : GoInterface, srvNodeAddr s ↦□ nd ∗ raftApplyCC γs n nd)

instance srvRaftNodeCC_persistent (s : Loc) (γs : ServerRaftNames) (n : NodeH) :
    Persistent (srvRaftNodeCC (GF := GF) s γs n) := by
  unfold srvRaftNodeCC; infer_instance

/-- The contract reads only the cluster. -/
theorem srvRaftNodeCC_congr (s : Loc) (γ1 γ2 : ServerRaftNames) (n : NodeH) (h : γ1.raft = γ2.raft) :
    srvRaftNodeCC (GF := GF) s γ1 n = srvRaftNodeCC s γ2 n := by
  unfold srvRaftNodeCC raftApplyCC; rw [h]

end addr

section apply
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The apply thread's view, optional** (`apply`, `applyEntries`, `applyAll`): `none` (a batch
with no conf entry: the raft loop keeps the view; until the repair also a static cluster), or the
view after the log
`L` the apply thread has applied, of the node `n`. -/
def dvView (γs : ServerRaftNames) (k0 : Nat) (dv : Option NodeH) (L : List EntryModel) : IProp GF :=
  match dv with
  | none => iprop(True)
  | some n => srvCfgView γs k0 n γs.pre L

/-- What the apply thread holds of the node for a batch with a view (persistent): the conf-change
contract and the committed log delivered through the batch `L`. -/
def dvRes (s : Loc) (γs : ServerRaftNames) (dv : Option NodeH) (L : List EntryModel) :
    IProp GF :=
  match dv with
  | none => iprop(True)
  | some n => letI := srvStor (GF := GF) γs.raft; iprop(srvRaftNodeCC s γs n ∗
      deliveredLogLb n γs.raft.cl srvClusterN (srvLE γs L))

instance dvRes_persistent (s : Loc) (γs : ServerRaftNames) (dv : Option NodeH)
    (L : List EntryModel) : Persistent (dvRes (GF := GF) s γs dv L) := by
  unfold dvRes; split <;> infer_instance

/-- **The premise on a batch's view**: without one, no conf entry (2026-10-30, the repair: one mode;
until then also a static cluster); with one, no entry at or below the consistent index `c` (no
replay: Go hands a replayed conf change to no one), the cluster at the server's rule (from the
start's consistent index `kc0` and the boot log, D43 M5d), started at index `0` with nothing
before, from a fresh start's consistent index `kc0 = 0` (T4 of `notes/ttlhttp-plan.md`, 2026-12-05:
the members' peer URLs are then the boot log's, `committed_peerURLs`). -/
def dvOk (γs : ServerRaftNames) (kc0 : w64) (dv : Option NodeH) (c f0 : w64)
    (ms : List EntryModel) : Prop :=
  (dv = none → ∀ m, m ∈ ms → m.typ ≠ W32 1) ∧
  ∀ n, dv = some n → uint.Z c < uint.Z f0 ∧
    γs.raft.rule = srvRule kc0 γs.raft.boot ∧ γs.pre = [] ∧ γs.ai0 = W64 0 ∧ kc0 = W64 0

/-- The node resources of `applyConfChange` (its precondition's): with a view, the node's
conf-change contract, the driver's `nodeConfig` at `v` and the committed log `l` delivered, and
(2026-10-30, the repair) the apply side's half of the running token (`dvRun`). (2026-12-04 to 2026-12-12 also the
view's row `v.membership = Membership.simple γs.raft.cfg`; member-start lead 14: the facts raft takes are
`srvCCBoot`'s, in `applyConfChange`'s premise.) -/
def dvCCPre (s : Loc) (γs : ServerRaftNames) (dv : Option NodeH) (v : ConfigView)
    (l : List LogEntry) : IProp GF :=
  match dv with
  | none => iprop(True)
  | some n => letI := srvStor (GF := GF) γs.raft; iprop(srvRaftNodeCC s γs n ∗ nodeConfig n γs.raft.cl srvClusterN v ∗
      deliveredLogLb n γs.raft.cl srvClusterN l ∗ nodeRunning n γs.raft.cl srvClusterN (1 : Qp).half)

/-- `applyConfChange`'s node answer: with a view, `nodeConfig` at `⟨k + 1, m'⟩`, and (2026-10-30)
the running token's half back. -/
def dvCCPost (γs : ServerRaftNames) (dv : Option NodeH) (k : Nat) (m' : Membership) :
    IProp GF :=
  match dv with
  | none => iprop(True)
  | some n => letI := srvStor (GF := GF) γs.raft
      iprop(nodeConfig n γs.raft.cl srvClusterN ⟨k + 1, m'⟩ ∗ nodeRunning n γs.raft.cl srvClusterN (1 : Qp).half)

/-- A normal entry keeps the view. -/
theorem dvView_normal (γs : ServerRaftNames) (k0 : Nat) (dv : Option NodeH) (L : List EntryModel)
    (m : EntryModel) (hm : m.typ = W32 0) :
    dvView (GF := GF) γs k0 dv L ⊢ dvView γs k0 dv (L ++ [m]) := by
  unfold dvView
  rcases dv with _ | n
  · exact .rfl
  · unfold srvCfgView
    iintro ⟨%v, Hc, %Hok⟩
    iexists v
    iframe Hc
    ipureintro
    rw [← List.append_assoc]
    exact ⟨Hok.1, srvCfgOkN_snoc_normal Hok.2 _ hm⟩

/-- (I-N; member-start lead 13) **The law `srvMemIds_cfg_inv`** (`ApplyRDefs.lean`, proved there as
`srvMemIds_cfg_law_holds`), stated here for the proofs that take it as a hypothesis (`raftNode.start`: its import cone
stays below `ApplyRDefs`): once `k0` or the committed log `L` reach the boot log's length, the applied members' ids
after `L` are the voters. -/
abbrev srvMemIds_cfg.law : Prop :=
  ∀ (γ : ServerRaftNames) (k0 : Nat) (L : List EntryModel) (E : CoPset),
    ↑srvLogN ⊆ E → γ.raft.boot.length ≤ max k0 (γ.pre ++ L).length →
    srvRaftLogInv (GF := GF) γ ∗ srvRLogLb γ L ⊢
      |={E}=> ⌜srvMemIds (W64 0) γ.raft.boot k0 (γ.pre ++ L) = γ.raft.cfg⌝

/-- (I-N; member-start lead 16) **The law `srvMemIds_pend_law_holds`** (`BootApplyCC.lean`), stated here for
`isRaftNodeIfc_of_isNode` (its import cone stays below `BootApplyCC`): a view whose membership is the applied
members' ids after a committed log is boot-pending only at or past that log's end (and past `k0`): `Advance`'s
pending guard. -/
abbrev srvMemIds_pend.law : Prop :=
  ∀ (γ : ServerRaftNames) (k0 : Nat) (L : List EntryModel) (v : ConfigView),
    v.membership = Membership.simple (srvMemIds (W64 0) γ.raft.boot k0 (γ.pre ++ L)) →
    srvRaftLogInv (GF := GF) γ ∗ srvRLogLb γ L ⊢
      |={⊤}=> ⌜bootPend γ.raft.cl v.applied v.membership → max k0 (γ.pre ++ L).length ≤ v.applied⌝

/-- (2026-10-30, the repair; D3) **No committed log has a `RemoveNode`**: its v1 conf entries are
the server's (`srv_committed_ccBoot`), `AddNode`s (`ccApplyOk`). What `dvView_cc`'s premise asks of
the log before the entry. -/
theorem srv_noRemovedIn (γ : ServerRaftNames) (L : List EntryModel) (E : CoPset)
    (hL : ↑srvLogN ⊆ E) :
    srvRaftLogInv (GF := GF) γ ∗ isCommittedLogLb γ.raft.cl (srvLE γ L) ⊢
      |={E}=> ⌜∀ x, ¬ RemovedIn (γ.pre ++ L) x⌝ := by
  iintro ⟨#Hinv, #Hl⟩
  imod srv_committed_ccBoot γ (srvLE γ L) E hL $$ [$Hinv $Hl] with %Hall
  imodintro
  ipureintro
  rintro x ⟨p, e, cc, hp, h1, h2, h3, -⟩
  have he : e.toLE ∈ srvLE γ L := by
    unfold srvLE; exact List.mem_map_of_mem (List.mem_of_getElem? hp)
  have := (Hall _ he h1 cc h2).1
  rw [h3] at this
  simp at this

/-- **A conf entry, at the view** (`applyConfChange`'s call): the view and the node's give the
node resources of `applyConfChange`'s spec at `v`, its premise (the change etcd hands raft,
`ccRaftEff` at the member buckets after `L` from `kc0`, at the entry's position `|pre ++ L|` of the
committed log delivered; D43 M5d: with a `RemoveNode`, under the dynamic mode's positional policy),
and back from its answer the view after the entry. -/
theorem dvView_cc (s : Loc) (γs : ServerRaftNames) (k0 : Nat) (dv : Option NodeH) (kc0 lid : w64)
    (L rest : List EntryModel) (m : EntryModel) (cm : ConfChangeM)
    (Hty : m.typ = W32 1) (Hdec : ccDecodeV1 m.data = some cm)
    (Hdyn : ∀ n, dv = some n → ccApplyOkR γs.raft cm ∧ lid ∈ γs.raft.cfg ∧
      withIdx ((γs.pre ++ L).map EntryModel.toLE) = γs.pre ++ L ∧
      srvMemIds (W64 0) γs.raft.boot k0 (γs.pre ++ L) =
        GMap.listToSet (γs.raft.vs.take (max k0 (γs.pre ++ L).length)) ∧
      srvMemIds (W64 0) γs.raft.boot k0 (γs.pre ++ (L ++ [m])) =
        GMap.listToSet (γs.raft.vs.take (max k0 (γs.pre ++ (L ++ [m])).length)) ∧
      (∀ x, γs.raft.vs[(γs.pre ++ L).length]? = some x →
        cm.nodeId = x ∧ membership.ccValidOn (restModel kc0 γs.raft.boot (γs.pre ++ L)).bk cm = true)) :
    dvView (GF := GF) γs k0 dv L ∗ dvRes s γs dv (L ++ m :: rest) ∗ (match dv with | none => iprop(True) | some n => (letI := srvStor (GF := GF) γs.raft; nodeRunning n γs.raft.cl srvClusterN (1 : Qp).half)) ⊢
      ∃ (v : ConfigView) (m' : Membership),
        dvCCPre s γs dv v (srvLE γs (L ++ m :: rest)) ∗
        ⌜∀ n, dv = some n →
          srvCCPre (srvRule kc0 γs.raft.boot) (srvLE γs (L ++ m :: rest)) v
            (.v1 (membership.ccRaftEff (restModel kc0 γs.raft.boot (γs.pre ++ L)).bk cm))
            (γs.pre ++ L).length m.toLE m' ∧
          srvCCBoot (srvRule kc0 γs.raft.boot) γs.raft.vs (srvLE γs (L ++ m :: rest)) v (γs.pre ++ L).length
            m.toLE (membership.ccRaftEff (restModel kc0 γs.raft.boot (γs.pre ++ L)).bk cm) ∧
          m' = Membership.simple (srvMemIds (W64 0) γs.raft.boot k0 (γs.pre ++ (L ++ [m]))) ∧
          srvMemIds (W64 0) γs.raft.boot k0 (γs.pre ++ (L ++ [m])) ⊆ γs.raft.cfg⌝ ∗
        (dvCCPost γs dv (γs.pre ++ L).length m' -∗ dvView γs k0 dv (L ++ [m]) ∗ (match dv with | none => iprop(True) | some n => (letI := srvStor (GF := GF) γs.raft; nodeRunning n γs.raft.cl srvClusterN (1 : Qp).half))) := by
  unfold dvView dvRes dvCCPre dvCCPost
  rcases dv with _ | n
  · iintro -
    iexists ⟨0, Membership.simple ∅⟩, Membership.simple ∅
    isplitr
    · itrivial
    isplitr
    · ipureintro; intro n h; cases h
    iintro -
    itrivial
  · unfold srvCfgView
    iintro ⟨⟨%v, Hc, %Hok⟩, ⟨#Hn, #Hd⟩, Hrun⟩
    obtain ⟨Hbnd, Hrow⟩ := Hok
    obtain ⟨Hcm, -, Hwi, HW, HW', Hnext⟩ := Hdyn n rfl
    have hlog : srvLE γs (L ++ m :: rest) = ((γs.pre ++ L) ++ m :: rest).map EntryModel.toLE := by
      simp [srvLE]
    have hlen : (γs.pre ++ (L ++ [m])).length = (γs.pre ++ L).length + 1 := by simp; omega
    rw [hlen] at HW'
    generalize heff : membership.ccRaftEff (restModel kc0 γs.raft.boot (γs.pre ++ L)).bk cm = eff
    -- (I-N; member-start lead 24a) the view's membership, the applied members', moved by the change to theirs after
    -- the entry: a new member inside the batch added, a member or a voter past it kept (`simple_bootStep`)
    have hs : Membership.applyChange (.v1 eff) v.membership =
        some (Membership.simple (srvMemIds (W64 0) γs.raft.boot k0 (γs.pre ++ (L ++ [m])))) := by
      rw [Hrow.2, HW, HW', ← heff]
      exact simple_bootStep γs.raft.vs k0 (γs.pre ++ L).length _ cm Hcm Hbnd Hnext
    have hk : ((γs.pre ++ L ++ m :: rest).map EntryModel.toLE)[(γs.pre ++ L).length]? = some m.toLE := by
      rw [List.map_append, List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]; rfl
    have hcc : m.toLE.isConfChange := .inl Hty
    have hsub : srvMemIds (W64 0) γs.raft.boot k0 (γs.pre ++ (L ++ [m])) ⊆ γs.raft.cfg := by
      rw [HW']
      refine (GMap.elem_of_subseteq _ _).2 fun x hx => ?_
      unfold SrvRaft.cfg
      rw [GMap.elem_of_list_to_set] at hx ⊢
      exact List.mem_of_mem_take hx
    iexists v, Membership.simple (srvMemIds (W64 0) γs.raft.boot k0 (γs.pre ++ (L ++ [m])))
    dsimp only
    iframe Hn Hc Hrun
    isplitr
    · rw [hlog]; iexact Hd
    isplitr
    · ipureintro
      intro n' h
      cases h
      rw [hlog]
      refine ⟨⟨Hrow.1, hk, hcc, ⟨.v1 eff, ?_, hs, hs, rfl⟩⟩,
        ⟨fun M => ?_, fun x hx => ?_, fun x hx => ?_⟩, rfl, hsub⟩
      · rw [srvRule_cc_at kc0 γs.raft.boot (γs.pre ++ L) m rest cm Hty Hdec Hwi, heff]
      · rw [srvRule_cc_at kc0 γs.raft.boot (γs.pre ++ L) m rest cm Hty Hdec Hwi, heff]
      · -- (I-N) the view's membership the applied members', which hold the first voters
        rw [Hrow.2, HW]
        show x ∈ GMap.listToSet _
        rw [GMap.elem_of_list_to_set]
        exact (List.take_prefix_take_left (Nat.le_max_right _ _)).subset hx
      · -- (I-N) at a bootstrap position the entry's change validates: handed raft as it is
        obtain ⟨hid, hval⟩ := Hnext x hx
        rw [← heff]
        unfold membership.ccRaftEff
        rw [if_pos hval]
        exact ⟨(Hcm : ccApplyOk _ cm).1, hid⟩
    iintro ⟨Hc', Hrun'⟩
    iframe Hrun'
    iexists ⟨(γs.pre ++ L).length + 1, _⟩
    iframe Hc'
    ipureintro
    refine ⟨Hbnd, by simp; omega, ?_⟩
    rw [← List.append_assoc]

end apply

end EtcdGrove
end Perennial
