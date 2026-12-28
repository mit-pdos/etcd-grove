-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/InvApiBoot.lean` (etc/copy-part.py; rerun it, do not edit).
/-
# Raft's node API: a new cluster with a bootstrap log (2026-10-30, stage R5)

The definitions behind `InvNodeRule.lean`'s sealed `nodeBoot`, and `cluster_alloc_boot_impl`, the
bootstrap-log form of `cluster_alloc` (its empty-log form is `cluster_alloc_dec_impl`,
`InvApiDecAlloc.lean`): the cluster of client decisions of `InvApiDec.lean` (raft's dynamic mode of the
base decoder that decides nothing, from the voters' membership, with snapshots and a registry of them),
whose committed log starts with the bootstrap log `boot` -- one `AddNode` per voter, as raft's
`Bootstrap` writes it (`BootLog`) -- and whose nodes start at the bootstrap state (`bootPState`: term
`1`, the log `boot` committed), for `StartNode` (`nodeBootU`: the node's part, the boot log's bytes,
`bootMarshal`, and the term budget at the bootstrap term). The boot conf entries are not decided here:
the client decides them as any committed conf entry (`confDecide`).

No join authority: every node is allocated at the bootstrap state, and raft's protocol keeps the
bootstrap log a prefix of every node's log (`Protocol/Ghost.lean`), which a newcomer's `RestartNode` on
an empty storage would not be.
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.InvApiJoin
public import KvRaft.Proof.go_etcd_io.raft.v3.InvBoot
import all KvRaft.Proof.go_etcd_io.raft.v3.InvNode

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace ApiImpl

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

end boot

section bootHeap41
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **A founder's start token in a cluster with a bootstrap log** (`InvNodeRule`'s `nodeBoot`): node
`id`, one of the voters `ps`, of the cluster; raft's names those of the voters' membership and of the
bootstrap log of the peers `ps` (`BootLogOk`), whose bytes are `Marshal`'s at the peers' changes with
the contexts `ctxs` (`bootMarshal`), committed; the term budget at the bootstrap term. (2026-11-01,
durability stage I-7: persistent; until then also the node's raft ghost state at the bootstrap state
and its (empty) table of views, which moved to `raftStateU`/`nodeVacantU`.) -/
def nodeBootU (γ : Cluster) (N : Namespace) (ps : List w64) (ctxs : List (List w8)) (id : w64) :
    IProp GF :=
  iprop(isClusterU γ N ∗
    ⌜id ∈ ps ∧ ps.Nodup ∧ W64 0 ∉ ps ∧ (ps.length : Int) < 2 ^ 62 ∧
      γ.raft.reCfg = GMap.listToSet ps ∧
      (∃ g, ModeDec γ (Membership.simple (GMap.listToSet ps)) g) ∧ BootLogOk ps γ.raft.reBoot⌝ ∗
    bootMarshal ps ctxs γ.raft.reBoot ∗ isCommitted γ.raft γ.raft.reBoot ∗
    inv budgetN (budgetInv γ.bud) ∗ termLB γ.bud (W64 1))


end bootHeap41

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end boot

section bootHeap72
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

instance nodeBootU_persistent (γ : Cluster) (N : Namespace) (ps : List w64) (ctxs : List (List w8))
    (id : w64) : Persistent (nodeBootU (GF := GF) γ N ps ctxs id) := by
  unfold nodeBootU; infer_instance


end bootHeap72

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
/-- No entry of a bootstrap log is an empty `ConfChangeV2` (each is a `ConfChange`, type `1`). -/
theorem bootLogOk_noEmptyV2 {ps : List w64} {L : List EntryM} (H : BootLogOk ps L) :
    ∀ x ∈ L, ¬ IsEmptyV2 x := by
  rintro x hx ⟨_, h⟩
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
  obtain ⟨-, -, Hty, -⟩ := H.2.2 k x hk
  rw [Hty] at h
  have := congrArg (fun x : w32 => uint.Z x) h
  revert this; decide

/-- An entry of `LogEntry.toEntries boot base` has the data of an entry of `boot`. -/
theorem toEntries_data_mem {boot : List LogEntry} {base : Nat} {e : EntryM}
    (he : e ∈ LogEntry.toEntries boot base) : ∃ e0 ∈ boot, e.Data' = e0.data := by
  unfold LogEntry.toEntries at he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  rw [List.length_mapIdx] at hi
  refine ⟨boot[i], List.getElem_mem hi, ?_⟩
  simp [List.getElem_mapIdx, LogEntry.toEntryM]

end boot

section bootG
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- (etcd-dist D7, 2026-11-23) **`nodeBootU` but `proto.Marshal`'s contract** (`bootMarshal`, a WP at the
holder's heap): what a deployment's start, which has no heap, allocates for each voter; the voter's own
`bootMarshal` makes it `nodeBootU` (`nodeBootU_of_G`). -/
def nodeBootUG (γ : Cluster) (N : Namespace) (ps : List w64) (ctxs : List (List w8)) (id : w64) :
    IProp GF :=
  iprop(isClusterU γ N ∗
    ⌜id ∈ ps ∧ ps.Nodup ∧ W64 0 ∉ ps ∧ (ps.length : Int) < 2 ^ 62 ∧
      γ.raft.reCfg = GMap.listToSet ps ∧
      (∃ g, ModeDec γ (Membership.simple (GMap.listToSet ps)) g) ∧ BootLogOk ps γ.raft.reBoot⌝ ∗
    isCommitted γ.raft γ.raft.reBoot ∗
    inv budgetN (budgetInv γ.bud) ∗ termLB γ.bud (W64 1))

instance nodeBootUG_persistent (γ : Cluster) (N : Namespace) (ps : List w64) (ctxs : List (List w8))
    (id : w64) : Persistent (nodeBootUG (GF := GF) γ N ps ctxs id) := by
  unfold nodeBootUG; infer_instance

/-- (2026-12-28, joining a bootstrapped cluster) **`cluster_alloc_boot_implG_tr` with slots for later
members**: the voters `vs` found the cluster (its bootstrap log, its initial configuration, their
`nodeBootUG`), and each id of `js` (distinct, not `0`, no voter) gets what a node that has never run
owns, its durable state at `RaftState.init` and its vacant slot, and nothing of the bootstrap: it is in
no configuration until the log adds it. The ids that may ever campaign are the voters and `js`.
(etcd-dist D7, 2026-11-23) **`cluster_alloc_boot_impl_tr` over the global ghost state**: without
`proto.Marshal`'s contract, each voter's `nodeBootUG` (`nodeBootU` but `bootMarshal`, a WP at the holder's
heap). **A new cluster of client decisions with a bootstrap log**, of the voters `vs` (`InvNodeRule`'s
`cluster_alloc` at a non-empty `boot`), (2026-11-11, trace-check S7 part 2) of the trace mode `tr`
(`cluster_alloc_traced`; `cluster_alloc_boot_impl` is this at `none`). -/
theorem cluster_alloc_boot_join_implG_tr (N : Namespace) (vs js : List w64) (ctxs : List (List w8))
    (boot : List LogEntry) (dup : Bool) (sl : w64 → Option GName) (tr : Option GName) (E : CoPset)
    -- (raft-entsize §2) the bound on proposed data (`RaftNames.maxData`): at most `2^31`, and met
    -- by the bootstrap log's entries
    (mxd : Option Nat) (Hmxd : ∀ b, mxd = some b → b ≤ 2 ^ 31)
    (HmxdB : ∀ b, mxd = some b → ∀ e ∈ boot, e.data.length ≤ b)
    -- (auth-lease S4, 2026-11-16, L-r6) the no-snapshot mode (`RaftNames.reNoSnap`), the caller's
    -- choice, only with a bootstrap log
    (ns : Bool) (Hns0 : ns = true → boot ≠ []) :
    receiptBound GF ≤ 2 ^ 64 - 2 → vs ≠ [] → vs.Nodup → W64 0 ∉ vs → (vs.length : Int) < 2 ^ 62 →
    js.Nodup → (∀ j ∈ js, j ∉ vs ∧ j ≠ W64 0) →
    BootLog vs ctxs boot →
    ⊢ |={E}=> ∃ γ,
        ⌜γ.raft.dup = dup ∧ γ.raft.reSnapLoc = sl ∧ γ.raft.reBoot.length = boot.length ∧
          γ.raft.reTrace = tr ∧ γ.raft.maxData = mxd ∧ γ.raft.reNoSnap = ns ∧
          γ.raft.reBoot = LogEntry.toEntries boot 0 ∧
          (GMap.domSet γ.raft.reWins ∪ GMap.domSet γ.raft.reCamp) = GMap.listToSet (vs ++ js) ∧
          γ.raft.reCfg = GMap.listToSet vs⌝ ∗
          ownCommittedOps (GF := GF) γ boot ∗
        ownReadCtxs γ ∅ ∗ isClusterU γ N ∗ ownConfDecisionsU γ ∅ ∗
        confAtU γ 0 (Membership.simple (GMap.listToSet vs)) ∗ ownSnapsMadeU γ [] ∗
        isCommittedLogLb γ boot ∗
        ([∗list] id ∈ vs, nodeBootUG γ N vs ctxs id ∗ raftStateU γ id RaftState.init ∗
          nodeVacantU γ id) ∗
        [∗list] id ∈ js, raftStateU γ id RaftState.init ∗ nodeVacantU γ id := by
  intro Hrb Hne Hnd Hnz Hlen Hjnd Hj HB
  imod budget_alloc_boot (GF := GF) Hrb E with ⟨%bud, #Hbinv, #Htlb⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Loc) (V := CfgNames) with ⟨%tab, Htab⟩
  imod mono_list_own_alloc (GF := GF) ([] : List (w64 × List w8)) with ⟨%g, Hreg, -⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Option ConfChangeIM) with ⟨%gd, Hdm⟩
  have Hok := BootLog_ok HB
  have Hwf := Hok.wf Hnd
  have Hcne := listToSet_ne_empty vs Hne
  have Hnz' : W64 0 ∉ GMap.listToSet vs := fun h => Hnz ((GMap.elem_of_list_to_set _ _).1 h)
  have Hnzj : W64 0 ∉ GMap.listToSet (vs ++ js) := fun h => by
    rcases List.mem_append.1 ((GMap.elem_of_list_to_set _ _).1 h) with h | h
    · exact Hnz h
    · exact (Hj _ h).2 rfl
  have Hndj : (vs ++ js).Nodup :=
    List.nodup_append.2 ⟨Hnd, Hjnd, fun a ha b hb hab => (Hj b hb).1 (hab ▸ ha)⟩
  have Hsz : GMap.size (GMap.listToSet vs) < 2 ^ 62 := by
    rw [GMap.size_list_to_set vs Hnd]; omega
  have Hv := memValid_simple (GMap.listToSet vs) Hcne Hsz
  let c0 := Membership.simple (GMap.listToSet vs)
  let md : RNMode := .dyn noDec (stOf c0) Hv.1 Hv.2
  let dc := DynCfg.ofFold noDec (stOf c0) Hv.1
  ihave Hcl := api_alloc_client (GF := GF) N E (GMap.listToSet vs) vs ctxs boot bud md tab
    (some (DynCfg.all dc)) HB
  imod ownRaftGhost_alloc_core_reg_tr E (GMap.listToSet vs) (GMap.listToSet (vs ++ js)) (some (DynCfg.all dc))
    (fun _ _ => True) (LogEntry.toEntries boot 0) (W64 1) (allocOut N boot bud md tab) none
    (fun _ h => by cases h)
    ns (fun h => by
      have := Hns0 h
      intro he
      have hl := congrArg List.length he
      rw [toEntries_length] at hl
      exact this (List.length_eq_zero_iff.1 hl))
    false (fun h => by cases h) (fun _ _ => True) sl
    (N .@ "raft") N (some g) (some gd) dup tr mxd Hmxd
    (fun b hb e he => by
      obtain ⟨e0, he0, hd⟩ := toEntries_data_mem he
      rw [hd]; exact HmxdB b hb e0 he0)
    Hcne Hnzj Hwf
    (fun _ => by rw [show uint.Z (W64 1) = 1 from rfl]; exact Int.le_refl _)
    $$ Hcl with ⟨%γr, %Hdom, %Hγ, #Hcinv, #Hc0, Hnodes, Hout, Hcr, -⟩
  obtain ⟨Hcfg, Hdyn, -, HbootL, -, Hns, Hnx, Hsok, Hsl, HNs, Hcert, Hrg, Hrd, Hdup, Htr0, Hmxd'⟩ := Hγ
  iunfold allocOut at Hout
  icases Hout with ⟨%γ, %Hγr, #HspT, #Hinv, Hops, Hctx, #Hblb⟩
  obtain ⟨Hγr, Hγb, Hγm, Hγt⟩ := Hγr
  subst Hγr
  have Hrn : DecNames γ c0 gd := by
    refine ⟨Hv.1, Hv, ?_, ?_, ?_, Hrd⟩
    · unfold RaftNames.dyn; rw [Hdyn]; simp [DynCfg.all_self, dc]
    · intro L d; rw [Hsok]; trivial
    · rw [Hrg]; simp
  have Hr0 : W64 0 ∉ c0.ids ∧ ∀ k, k ∈ c0.learnersNext → k ∉ c0.voters := by
    refine ⟨fun h' => ?_, fun _ h' => absurd h' (GMap.not_elem_of_empty _)⟩
    simp only [c0, Membership.ids, Membership.simple, GMap.elem_of_union] at h'
    rcases h' with ((h' | h') | h') | h'
    · exact Hnz' h'
    all_goals exact GMap.not_elem_of_empty _ h'
  have Hmr : ModeDec γ c0 gd := ⟨Hrn, ⟨Hv.1, Hv.2, Hγm⟩, Hr0⟩
  -- (raft-final, U7) the read credits' exchange, from every read credit and no receipt
  imod receipt_zero (GF := GF) with H0
  imod inv_alloc (N .@ "rdpool") E
    iprop(∃ (k c : Nat), ⧗ k ∗ rdCred γ.raft c ∗ ⌜2 ^ 64 - 2 ≤ k + c⌝) $$ [Hcr H0] with #Hpool
  · inext
    iexists 0, 2 ^ 64 - 2
    iframe H0 Hcr
    ipureintro; omega
  ihave #Hdc : isClusterU (GF := GF) γ N $$ []
  · unfold isClusterU rdPool
    isplitr
    · ipureintro
      refine ⟨⟨c0, gd, Hmr⟩, Hcert, ?_⟩
      rw [HbootL]; exact bootLogOk_noEmptyV2 Hok
    isplitr
    · unfold clusterInv
      iframe Hcinv Hinv HspT
      isplitr
      · ipureintro; exact HNs
      ipureintro; intro b hb
      refine ⟨Hmxd b (Hmxd' ▸ hb), fun e he => ?_⟩
      rw [HbootL] at he
      obtain ⟨e0, he0, hd⟩ := toEntries_data_mem he
      rw [hd]; exact HmxdB b (Hmxd' ▸ hb) e0 he0
    iframe Hpool
    ipureintro; exact Hrb
  imodintro
  iexists γ
  iframe Hops Hctx Hdc Hblb
  isplitr
  · ipureintro; refine ⟨Hdup, Hsl, by rw [HbootL, toEntries_length], Htr0, Hmxd', Hns, HbootL, ?_, Hcfg⟩
    rw [Hdom.2.1, Hdom.2.2]
    apply GMap.ext; intro k
    rw [GMap.lookup_union]
    cases GMap.listToSet (vs ++ js) !! k <;> rfl
  isplitl [Hdm]
  · unfold ownConfDecisionsU
    iexists c0, gd
    isplitr; · ipureintro; exact Hmr
    rw [show (∅ : GMap Nat ConfDecision).fmap ConfDecision.toOpt = ∅ from GMap.ext fun _ => rfl]
    iframe Hdm
    imodintro
    iintro %k %d %h
    exact absurd h (by simp)
  isplitr
  · unfold confAtU
    iexists [], ∅
    isplitr; · iapply isCommittedLogLb_nil_impl
    isplitr; · iapply decLb_empty
    ipureintro
    exact ⟨Nat.le_refl _, c0, gd, Hmr, rfl⟩
  isplitl [Hreg]
  · unfold ownSnapsMadeU
    iexists g, []
    iframe Hreg
    isplitr; · ipureintro; exact ⟨Hrg, .nil⟩
    imodintro
    iapply (BigSepL.bigSepL_nil).2; iempintro
  -- each voter's part: its durable state at the initial state, its vacant slot
  ihave #Htlb0 : termLB (GF := GF) bud (W64 0) $$ []
  · iapply termLB_le bud (W64 1) (W64 0) (by decide) $$ Htlb
  ihave Hall := bigSepM_listToSet (fun id => iprop(raftStateU (GF := GF) γ id RaftState.init ∗
    nodeVacantU γ id)) (vs ++ js) Hndj $$ [Hnodes]
  · iapply BigSepM.bigSepM_impl $$ Hnodes
    imodintro
    iintro %id %u %_ ⟨Hg, Ht⟩
    unfold raftStateU nodeVacantU
    rw [Hγb, show RaftState.init.term = W64 0 from rfl]
    iframe Hg Hbinv Ht Htlb0
  icases (BigSepL.bigSepL_append (Φ := fun _ id => iprop(raftStateU (GF := GF) γ id RaftState.init ∗
    nodeVacantU γ id))).1 $$ Hall with ⟨Hvs, Hjs⟩
  iframe Hjs
  iapply BigSepL.bigSepL_impl $$ Hvs
  imodintro
  iintro %k %id %Hid ⟨Hg, Ht⟩
  have Hin : id ∈ vs := List.mem_of_getElem? Hid
  unfold nodeBootUG
  rw [HbootL, Hγb]
  iframe Hdc Hg Hc0 Hbinv Htlb Ht
  ipureintro
  exact ⟨Hin, Hnd, Hnz, Hlen, Hcfg, ⟨gd, Hmr⟩, Hok⟩

/-- (etcd-dist D7, 2026-11-23) **`cluster_alloc_boot_impl_tr` over the global ghost state**: without
`proto.Marshal`'s contract, each voter's `nodeBootUG` (`nodeBootU` but `bootMarshal`, a WP at the holder's
heap). **A new cluster of client decisions with a bootstrap log**, of the voters `vs` (`InvNodeRule`'s
`cluster_alloc` at a non-empty `boot`), (2026-11-11, trace-check S7 part 2) of the trace mode `tr`
(`cluster_alloc_traced`; `cluster_alloc_boot_impl` is this at `none`). -/
theorem cluster_alloc_boot_implG_tr (N : Namespace) (vs : List w64) (ctxs : List (List w8))
    (boot : List LogEntry) (dup : Bool) (sl : w64 → Option GName) (tr : Option GName) (E : CoPset)
    -- (raft-entsize §2) the bound on proposed data (`RaftNames.maxData`): at most `2^31`, and met
    -- by the bootstrap log's entries
    (mxd : Option Nat) (Hmxd : ∀ b, mxd = some b → b ≤ 2 ^ 31)
    (HmxdB : ∀ b, mxd = some b → ∀ e ∈ boot, e.data.length ≤ b)
    -- (auth-lease S4, 2026-11-16, L-r6) the no-snapshot mode (`RaftNames.reNoSnap`), the caller's
    -- choice, only with a bootstrap log
    (ns : Bool) (Hns0 : ns = true → boot ≠ []) :
    receiptBound GF ≤ 2 ^ 64 - 2 → vs ≠ [] → vs.Nodup → W64 0 ∉ vs → (vs.length : Int) < 2 ^ 62 →
    BootLog vs ctxs boot →
    ⊢ |={E}=> ∃ γ,
        ⌜γ.raft.dup = dup ∧ γ.raft.reSnapLoc = sl ∧ γ.raft.reBoot.length = boot.length ∧
          γ.raft.reTrace = tr ∧ γ.raft.maxData = mxd ∧ γ.raft.reNoSnap = ns ∧
          γ.raft.reBoot = LogEntry.toEntries boot 0 ∧
          (GMap.domSet γ.raft.reWins ∪ GMap.domSet γ.raft.reCamp) = GMap.listToSet vs⌝ ∗
          ownCommittedOps (GF := GF) γ boot ∗
        ownReadCtxs γ ∅ ∗ isClusterU γ N ∗ ownConfDecisionsU γ ∅ ∗
        confAtU γ 0 (Membership.simple (GMap.listToSet vs)) ∗ ownSnapsMadeU γ [] ∗
        isCommittedLogLb γ boot ∗
        [∗list] id ∈ vs, nodeBootUG γ N vs ctxs id ∗ raftStateU γ id RaftState.init ∗
          nodeVacantU γ id := by
  intro Hrb Hne Hnd Hnz Hlen HB
  imod cluster_alloc_boot_join_implG_tr (GF := GF) N vs [] ctxs boot dup sl tr E mxd Hmxd HmxdB ns Hns0
    Hrb Hne Hnd Hnz Hlen List.nodup_nil (fun _ h => by cases h) HB
    with ⟨%γ, %Hd, Hops, Hctx, #Hcl, Hdec, #Hca, Hsm, #Hlb, Hbs, -⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := Hd
  imodintro
  iexists γ
  iframe Hops Hctx Hcl Hdec Hca Hsm Hlb Hbs
  ipureintro
  exact ⟨h1, h2, h3, h4, h5, h6, h7, by rw [h8, List.append_nil]⟩

end bootG

section bootHeap79
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (etcd-dist D7) **`nodeBootU` is `nodeBootUG` with the bootstrap log's `bootMarshal`.** -/
theorem nodeBootU_of_G (γ : Cluster) (N : Namespace) (ps : List w64) (ctxs : List (List w8)) (id : w64) :
    nodeBootUG (GF := GF) γ N ps ctxs id ∗ bootMarshal ps ctxs γ.raft.reBoot ⊣⊢
      nodeBootU (GF := GF) γ N ps ctxs id := by
  unfold nodeBootUG nodeBootU
  constructor
  · iintro ⟨⟨#Hc, %Hp, #Hi, #Hb, #Ht⟩, #Hm⟩
    iframe Hc Hi Hb Ht Hm
    ipureintro; exact Hp
  · iintro ⟨#Hc, %Hp, #Hm, #Hi, #Hb, #Ht⟩
    iframe Hc Hi Hb Ht Hm
    ipureintro; exact Hp

/-- **A new cluster of client decisions with a bootstrap log**, of the voters `vs` (`InvNodeRule`'s
`cluster_alloc` at a non-empty `boot`), (2026-11-11, trace-check S7 part 2) of the trace mode `tr`
(`cluster_alloc_traced`; `cluster_alloc_boot_impl` is this at `none`). -/
theorem cluster_alloc_boot_impl_tr (N : Namespace) (vs : List w64) (ctxs : List (List w8))
    (boot : List LogEntry) (dup : Bool) (sl : w64 → Option GName) (tr : Option GName) (E : CoPset)
    -- (raft-entsize §2) the bound on proposed data (`RaftNames.maxData`): at most `2^31`, and met
    -- by the bootstrap log's entries
    (mxd : Option Nat) (Hmxd : ∀ b, mxd = some b → b ≤ 2 ^ 31)
    (HmxdB : ∀ b, mxd = some b → ∀ e ∈ boot, e.data.length ≤ b)
    -- (auth-lease S4, 2026-11-16, L-r6) the no-snapshot mode (`RaftNames.reNoSnap`), the caller's
    -- choice, only with a bootstrap log
    (ns : Bool) (Hns0 : ns = true → boot ≠ []) :
    receiptBound GF ≤ 2 ^ 64 - 2 → vs ≠ [] → vs.Nodup → W64 0 ∉ vs → (vs.length : Int) < 2 ^ 62 →
    BootLog vs ctxs boot →
    ⊢ bootMarshal (GF := GF) vs ctxs (LogEntry.toEntries boot 0) ={E}=∗ ∃ γ,
        ⌜γ.raft.dup = dup ∧ γ.raft.reSnapLoc = sl ∧ γ.raft.reBoot.length = boot.length ∧
          γ.raft.reTrace = tr ∧ γ.raft.maxData = mxd ∧ γ.raft.reNoSnap = ns⌝ ∗
          ownCommittedOps (GF := GF) γ boot ∗
        ownReadCtxs γ ∅ ∗ isClusterU γ N ∗ ownConfDecisionsU γ ∅ ∗
        confAtU γ 0 (Membership.simple (GMap.listToSet vs)) ∗ ownSnapsMadeU γ [] ∗
        isCommittedLogLb γ boot ∗
        [∗list] id ∈ vs, nodeBootU γ N vs ctxs id ∗ raftStateU γ id RaftState.init ∗
          nodeVacantU γ id := by
  intro Hrb Hne Hnd Hnz Hlen HB
  iintro #Hm
  imod cluster_alloc_boot_implG_tr (GF := GF) N vs ctxs boot dup sl tr E mxd Hmxd HmxdB ns Hns0 Hrb Hne
    Hnd Hnz Hlen HB with ⟨%γ, %Hd, Hops, Hctx, #Hcl, Hdec, #Hca, Hsm, #Hlb, Hbs⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := Hd
  imodintro
  iexists γ
  iframe Hops Hctx Hcl Hdec Hca Hsm Hlb
  isplitr
  · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6⟩
  iapply BigSepL.bigSepL_impl $$ Hbs
  imodintro
  iintro %k %id %_ ⟨Hg, Hr⟩
  iframe Hr
  iapply (nodeBootU_of_G γ N vs ctxs id).1
  rw [h7]
  iframe Hg
  iexact Hm

end bootHeap79

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end boot

section bootHeap225
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **A new cluster of client decisions with a bootstrap log**, untraced (`cluster_alloc_boot_impl_tr`
at `none`). -/
theorem cluster_alloc_boot_impl (N : Namespace) (vs : List w64) (ctxs : List (List w8))
    (boot : List LogEntry) (dup : Bool) (sl : w64 → Option GName) (E : CoPset)
    -- (raft-entsize §2) the bound on proposed data, as `cluster_alloc_boot_impl_tr`'s
    (mxd : Option Nat) (Hmxd : ∀ b, mxd = some b → b ≤ 2 ^ 31)
    (HmxdB : ∀ b, mxd = some b → ∀ e ∈ boot, e.data.length ≤ b)
    -- (auth-lease S4, L-r6) the no-snapshot mode, as `cluster_alloc_boot_impl_tr`'s
    (ns : Bool) (Hns0 : ns = true → boot ≠ []) :
    receiptBound GF ≤ 2 ^ 64 - 2 → vs ≠ [] → vs.Nodup → W64 0 ∉ vs → (vs.length : Int) < 2 ^ 62 →
    BootLog vs ctxs boot →
    ⊢ bootMarshal (GF := GF) vs ctxs (LogEntry.toEntries boot 0) ={E}=∗ ∃ γ,
        ⌜γ.raft.dup = dup ∧ γ.raft.reSnapLoc = sl ∧ γ.raft.reBoot.length = boot.length ∧
          γ.raft.reTrace = none ∧ γ.raft.maxData = mxd ∧ γ.raft.reNoSnap = ns⌝ ∗
          ownCommittedOps (GF := GF) γ boot ∗
        ownReadCtxs γ ∅ ∗ isClusterU γ N ∗ ownConfDecisionsU γ ∅ ∗
        confAtU γ 0 (Membership.simple (GMap.listToSet vs)) ∗ ownSnapsMadeU γ [] ∗
        isCommittedLogLb γ boot ∗
        [∗list] id ∈ vs, nodeBootU γ N vs ctxs id ∗ raftStateU γ id RaftState.init ∗
          nodeVacantU γ id :=
  cluster_alloc_boot_impl_tr N vs ctxs boot dup sl none E mxd Hmxd HmxdB ns Hns0



end bootHeap225

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
end boot

end ApiImpl
end EtcdGrove
end Perennial
