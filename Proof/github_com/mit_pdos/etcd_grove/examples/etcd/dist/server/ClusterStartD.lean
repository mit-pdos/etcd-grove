/- Lean-first (no Rocq counterpart).

# `etcd/dist/server`: the cluster's start at the members' shares (`notes/etcd-dist-plan.md` §21.1, step 2)

`clusterStartD`: the start of a well-formed deployment's cluster over the global ghost state (no heap), giving every
member its share `memberShareD` (N5's, what `member_boot_dist` takes) and the client machines the members' client
address facts. It is `etcdClusterStart` (`ClusterStart.lean`) with the peer addresses set **after** the allocation:
`memberShareD`'s peer facts are `S5Interim.lean`'s `peerAddrG`, the raft protocol of the cluster's network names (of
its raft names `c.γ` and stream registry `c.net`; `peerAddrFactsAt`, #84 S4), which exist only once `clusterAllocN`
has chosen them. In order:
- `clusterAllocN` over the members' ids, at `bootstrap`'s peers and contexts (`distPs d`, `distCtxs d`: `BootFacts`'s
  `BootCore`; the peers a permutation of the ids by `BootGoD.of_wf`), lease mode `none`, and the compaction mode and
  retention the deployment's compactor is configured for (`compactorCfg_of_wf`);
- the cluster's stream registry allocated (`peerRegInv_alloc`), and every member's peer address set to the
  cluster's raft protocol (`peerAddrG_set` at it, the directory `dirD d` and `c.γ`, `peersAt_start`; the addresses'
  `addrUnset` are the program start's, `clusterStartDC`'s precondition);
- every member's client address set to serve etcd's table for its id at the cluster's view (`etcdAddr_set` at
  `c.view`, `clientsAt_start`);
- member `i`'s share from its slice and the persistent facts (`memberShares_of_at`).
It also returns the client's `etcdKV` at the boot state (the lease mode `none`) and that the KV names' start log is
the empty one, for the kv instance's store (`kvremote/MembersStart.lean`).

No axiom, no `sorry`, no hypothesis beyond a bound on the receipt budget.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.BootGoD

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart

attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ## The deployment's members as the start's (pure) -/

section pure
variable [GooseExts]

theorem map_zip_map_self {α β γ : Type _} (l : List α) (f : α → β) (g : α × β → γ) :
    (l.zip (l.map f)).map g = l.map (fun a => g (a, f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, ih]

/-- **The start's members are the deployment's**, each with its id. -/
theorem cmsD_eq (d : Deployment) :
    cmsD d = d.members.map (fun m => (⟨m.peer, m.client, memberId (go!"http://" ++ m.peer) d.token⟩ :
      ClusterMember)) := by
  unfold cmsD Deployment.ids
  rw [map_zip_map_self]

theorem cmsD_ids (d : Deployment) : (cmsD d).map (·.id) = d.ids := by
  rw [cmsD_eq, List.map_map]
  rfl

/-- Member `k`'s id and client address, as `memberShareD` reads them. -/
theorem members_getD_ids (d : Deployment) (k : Nat) (m : Member) (hk : d.members[k]? = some m) :
    d.ids.getD k (W64 0) = memberId (go!"http://" ++ m.peer) d.token ∧
      (d.members.getD k ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client = m.client := by
  constructor
  · simp [Deployment.ids, List.getD_eq_getElem?_getD, hk]
  · simp [List.getD_eq_getElem?_getD, hk]

theorem le_sum_map_of_mem {α : Type _} (l : List α) (f : α → Nat) (a : α) (h : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- **The members' lessor names, padded to all of `w64`** (#50 F7, L4): `f` on the members `ids`, and above every
member's name, one apart, off them. -/
def lsPad (ids : List w64) (f : w64 → GName) : w64 → GName :=
  fun x => if x ∈ ids then f x else (ids.map f).sum + 1 + uint.nat x

/-- **The members' auth names, padded to all of `w64`**: `g` on the members `ids`, and off them a record whose
fields are all one name above every member's history name. -/
def auPad (ids : List w64) (g : w64 → EtcdGrove.auth.AuthNames) : w64 → EtcdGrove.auth.AuthNames :=
  fun x => if x ∈ ids then g x else
    let n := (ids.map (fun y => (g y).hist)).sum + 1 + uint.nat x
    ⟨n, n, n, n, n, n, n, n, n, n, n, n, n⟩

theorem lt_add_one_add (s n : Nat) : ¬ s + 1 + n ≤ s :=
  Nat.not_le.2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.le_add_right _ _))

theorem lsPad_inj (ids : List w64) (f : w64 → GName)
    (hf : ∀ a ∈ ids, ∀ b ∈ ids, f a = f b → a = b) : ∀ a b, lsPad ids f a = lsPad ids f b → a = b := by
  intro a b h
  unfold lsPad at h
  by_cases ha : a ∈ ids <;> by_cases hb : b ∈ ids
  · rw [if_pos ha, if_pos hb] at h; exact hf a ha b hb h
  · rw [if_pos ha, if_neg hb] at h
    have h3 : f a ≤ (ids.map f).sum := le_sum_map_of_mem ids f a ha
    rw [h] at h3; exact absurd h3 (lt_add_one_add _ _)
  · rw [if_neg ha, if_pos hb] at h
    have h3 : f b ≤ (ids.map f).sum := le_sum_map_of_mem ids f b hb
    rw [← h] at h3; exact absurd h3 (lt_add_one_add _ _)
  · rw [if_neg ha, if_neg hb] at h
    exact uint_nat_inj a b (Nat.add_left_cancel h)

theorem auPad_inj (ids : List w64) (g : w64 → EtcdGrove.auth.AuthNames)
    (hg : ∀ a ∈ ids, ∀ b ∈ ids, (g a).hist = (g b).hist → a = b) :
    ∀ a b, auPad ids g a = auPad ids g b → a = b := by
  intro a b h
  have h' := congrArg EtcdGrove.auth.AuthNames.hist h
  unfold auPad at h'
  by_cases ha : a ∈ ids <;> by_cases hb : b ∈ ids
  · rw [if_pos ha, if_pos hb] at h'; exact hg a ha b hb h'
  · rw [if_pos ha, if_neg hb] at h'
    have h3 : (g a).hist ≤ (ids.map (fun y => (g y).hist)).sum := le_sum_map_of_mem ids (fun y => (g y).hist) a ha
    rw [h'] at h3; exact absurd h3 (lt_add_one_add _ _)
  · rw [if_neg ha, if_pos hb] at h'
    have h3 : (g b).hist ≤ (ids.map (fun y => (g y).hist)).sum := le_sum_map_of_mem ids (fun y => (g y).hist) b hb
    rw [← h'] at h3; exact absurd h3 (lt_add_one_add _ _)
  · rw [if_neg ha, if_neg hb] at h'
    exact uint_nat_inj a b (Nat.add_left_cancel h')

end pure

section compactor
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]

/-- **The compactor's slot at the deployment's configuration**: a well-formed deployment's compactor is off, in
revision mode at a positive retention, or in periodic mode at a period of at least 10ns (`ServerCfg.Supported`), so
some compaction mode and cluster retention meet `v3compactor.bootCfg` (off: no compaction; revision: the retention;
periodic: retention `0`). -/
theorem compactorCfg_of_wf {d : Deployment} (Hd : d.WellFormed) :
    ∃ cret : Nat, v3compactor.bootCfg d.cfg.compactorMode d.cfg.retention cret := by
  obtain ⟨⟨t, ⟨-, -, ⟨hc, -⟩, -, -⟩, hw⟩, -⟩ := Hd
  -- `WellFormed`'s conjuncts by their statements, not their positions
  have hs' : t.cfg.Supported := by grind [typed.Deployment.WellFormed]
  obtain ⟨hs, -⟩ := hs'
  revert hc hs
  cases t.cfg.compactor with
  | off =>
    intro hc _
    refine ⟨0, v3compactor.bootCfg_off _ _ _ ?_⟩
    first
      | (apply BitVec.eq_of_toInt_eq; simp only [sint.Z] at hc; rw [hc]; try (first | rfl | decide); done)
      | word
  | revision r =>
    intro hc hs
    obtain ⟨hm, hr, -⟩ := hc
    obtain ⟨h1, -⟩ := hs
    refine ⟨r, ?_⟩
    rw [hm]
    exact v3compactor.bootCfg_revision _ _ (by omega) (by omega)
  | periodic p =>
    intro hc hs
    obtain ⟨hm, hr, -⟩ := hc
    obtain ⟨h1, -⟩ := hs
    refine ⟨0, ?_⟩
    rw [hm]
    exact v3compactor.bootCfg_periodic _ _ (by omega) rfl

/-- **`compactorCfg_of_wf` with the token provider's tie** (#50 F7 S2 step 4): with auth on the slot is chosen as
the retention `0` (`v3compactor.bootCfg_cret0`: the compactor, if on, needs no retention), what the auth-on
allocation (`clusterAllocN`'s `Hon`) takes. -/
theorem compactorCfg_of_wf_auth {d : Deployment} (Hd : d.WellFormed) :
    ∃ cret : Nat, v3compactor.bootCfg d.cfg.compactorMode d.cfg.retention cret ∧
      (d.cfg.auth = true → cret = 0) := by
  obtain ⟨cret, h⟩ := compactorCfg_of_wf Hd
  cases hau : d.cfg.auth
  · exact ⟨cret, h, fun h' => nomatch h'⟩
  · exact ⟨0, v3compactor.bootCfg_cret0 h, fun _ => rfl⟩

end compactor

/-! ## The start -/

section start
variable {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
  [GoGlobalContext] [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

/-- A list of members' addresses, as a per-member conjunction: its peer address, its client address and, if it
serves its health endpoints, its health address. -/
theorem addrs_members (l : List Member) :
    ([∗list] a ∈ l.flatMap Member.addrs, addrUnset (Gg := G) a) ⊢
      [∗list] m ∈ l, addrUnset (Gg := G) m.peer ∗ addrUnset (Gg := G) m.client ∗
        [∗list] a ∈ m.healthAddrs, addrUnset (Gg := G) a := by
  induction l with
  | nil =>
    iintro -
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | cons m l ih =>
    rw [show (m :: l).flatMap Member.addrs = (m.peer :: m.client :: m.healthAddrs) ++ l.flatMap Member.addrs from rfl]
    iintro H
    icases BigSepL.bigSepL_append.1 $$ H with ⟨H0, H⟩
    icases BigSepL.bigSepL_cons.1 $$ H0 with ⟨Hp, H0⟩
    icases BigSepL.bigSepL_cons.1 $$ H0 with ⟨Hc, Hh⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hp Hc Hh]
    · isplitl [Hp]
      · iexact Hp
      isplitl [Hc]
      · iexact Hc
      · iexact Hh
    · iapply ih
      iexact H

theorem peers_cms (d : Deployment) :
    ([∗list] m ∈ d.members, addrUnset (Gg := G) m.peer) ⊢ [∗list] m ∈ cmsD d, addrUnset (Gg := G) m.peer := by
  rw [cmsD_eq, BigSepL.bigSepL_map] <;> exact .rfl

theorem clients_cms (d : Deployment) :
    ([∗list] m ∈ d.members, addrUnset (Gg := G) m.client) ⊢
      [∗list] m ∈ cmsD d, addrUnset (Gg := G) m.client := by
  rw [cmsD_eq, BigSepL.bigSepL_map] <;> exact .rfl

/-- **Every member's peer address set to the cluster's raft protocol** (`peerAddrG_set` at the registry `gr`, the
directory `dir` and `γ`, per member). -/
theorem peersAt_set (gr : GName) (dir : w64 → List GoString) (γ : SrvRaft) (γk : KVNames) (ns : List ClusterMember) :
    ⊢ regCtx (Gg := G) -∗ ([∗list] m ∈ ns, addrUnset (Gg := G) m.peer) ={⊤}=∗
      [∗list] m ∈ ns, peerAddrG (Gg := G) gr dir γ γk m.peer := by
  induction ns with
  | nil =>
    iintro #_ _
    imodintro
    iempintro
  | cons m ns ih =>
    iintro #Hreg Hs
    ihave Hs := BigSepL.bigSepL_cons.1 $$ Hs
    icases Hs with ⟨Ha, Hs⟩
    imod (peerAddrG_set ⊤ gr dir γ γk m.peer) $$ Hreg Ha with #Hp
    imod ih $$ Hreg Hs with #Hps
    imodintro
    iapply BigSepL.bigSepL_cons.2
    iframe #

/-- **The cluster's stream registry, and every member's peer address set to the cluster's raft protocol**
(`peerRegInv_alloc`, `peersAt_set`). -/
theorem peersAt_start (dir : w64 → List GoString) (γ : SrvRaft) (γk : KVNames) (ns : List ClusterMember) :
    ⊢ regCtx (Gg := G) -∗ ([∗list] m ∈ ns, addrUnset (Gg := G) m.peer) ={⊤}=∗
      ∃ gr : GName, peerAddrFactsAt (GF := GF) gr dir γ γk ns := by
  iintro #Hreg Hs
  imod (peerRegInv_alloc (Gg := G) ⊤) with ⟨%gr, #Hr⟩
  imod (peersAt_set gr dir γ γk ns) $$ Hreg Hs with #Hps
  imodintro
  iexists gr
  iunfold peerAddrFactsAt
  iframe #

/-- **Every member's client address set to serve etcd's table for its id at the view `Γ`** (`etcdAddr_set`, per
member). -/
theorem clientsAt_start (Γ : DistView) (ns : List ClusterMember) :
    ⊢ regCtx (Gg := G) -∗ ([∗list] m ∈ ns, addrUnset (Gg := G) m.client) ={⊤}=∗
      clientSvcFacts (GF := GF) ns Γ := by
  induction ns with
  | nil =>
    iintro #_ _
    imodintro
    iunfold clientSvcFacts
    iempintro
  | cons m ns ih =>
    iintro #Hreg Hs
    ihave Hs := BigSepL.bigSepL_cons.1 $$ Hs
    icases Hs with ⟨Ha, Hs⟩
    imod (etcdAddr_set ⊤ m.client Γ m.id) $$ Hreg Ha with #Hat
    imod ih $$ Hreg Hs with #Hcs
    imodintro
    iunfold clientSvcFacts
    iunfold clientSvcFacts at Hcs
    iapply BigSepL.bigSepL_cons.2
    iframe #

/-- **A start sets the members' client and health addresses to `Addr`'s facts**, at any cluster names. -/
abbrev addrsSet.law (d : Deployment) (Addr : ClusterNames → GoString → w64 → IProp GF) : Prop :=
  ∀ c : ClusterNames, ⊢ regCtx (Gg := G) -∗
    ([∗list] m ∈ d.members, addrUnset (Gg := G) m.client ∗ [∗list] a ∈ m.healthAddrs, addrUnset (Gg := G) a) ={⊤}=∗
      [∗list] n ∈ cmsD d, Addr c n.client n.id

theorem healths_set (fl : Member → Bool) (kf : Member → Option GName) (γk : KVNames) (ms : List Member) :
    ⊢ regCtx (Gg := G) -∗ ([∗list] m ∈ ms, [∗list] a ∈ m.healthAddrs, addrUnset (Gg := G) a) ={⊤}=∗
      [∗list] m ∈ ms, healthAddrAt (GF := GF) (fl m) m.health (kf m) γk := by
  induction ms with
  | nil =>
    iintro #_ _
    imodintro
    iempintro
  | cons m ms ih =>
    iintro #Hreg Hs
    icases BigSepL.bigSepL_cons.1 $$ Hs with ⟨Ha, Hs⟩
    imod (healthAddrAt_set (fl m) m (kf m) γk) $$ Hreg Ha with #Hh
    imod ih $$ Hreg Hs with #Hhs
    imodintro
    iapply BigSepL.bigSepL_cons.2
    iframe #

/-- Client address facts `Addr` set from the client addresses alone, with the health addresses' beside them. -/
theorem addrsSet_withHealth (d : Deployment) (hnd : d.ids.Nodup) (kf : w64 → Option GName)
    (Addr : ClusterNames → GoString → w64 → IProp GF)
    (hset : ∀ (c : ClusterNames) (ns : List ClusterMember),
      ⊢ regCtx (Gg := G) -∗ ([∗list] m ∈ ns, addrUnset (Gg := G) m.client) ={⊤}=∗
        [∗list] m ∈ ns, Addr c m.client m.id) :
    addrsSet.law d (withHealth d kf Addr) := by
  intro c
  iintro #Hreg Hs
  icases BigSepL.bigSepL_sep_eqv.1 $$ Hs with ⟨Hc, Hh⟩
  ihave Hc := clients_cms d $$ Hc
  imod (hset c (cmsD d)) $$ Hreg Hc with Hc
  imod (healths_set (fun m => d.cfg.auth || m.mayStop) (fun m => kf (memberId (go!"http://" ++ m.peer) d.token)) c.γk d.members) $$ Hreg Hh
    with Hh
  imodintro
  unfold withHealth
  iapply BigSepL.bigSepL_sep_eqv.2
  isplitl [Hc]
  · iexact Hc
  rw [cmsD_eq, BigSepL.bigSepL_map]
  iapply (BigSepL.bigSepL_mono (fun {_ m} hm => ?_)) $$ Hh
  rw [healthOf_member d hnd m (List.mem_of_getElem? hm), healthFl_member d hnd m (List.mem_of_getElem? hm)]

theorem slices_members (c : ClusterNames) (d : Deployment) (ps : List w64) (ctxs : List (List w8))
    (bl : List EntryM) :
    ([∗list] id ∈ d.ids, memberSliceOf (GF := GF) c d.ids ps ctxs bl id) ⊢
      [∗list] m ∈ d.members, memberSliceOf (GF := GF) c d.ids ps ctxs bl
        (memberId (go!"http://" ++ m.peer) d.token) := by
  rw [show d.ids = d.members.map (fun m => memberId (go!"http://" ++ m.peer) d.token) from rfl,
    BigSepL.bigSepL_map] <;> exact .rfl

theorem clientSvc_members (d : Deployment) (Γ : DistView) :
    clientSvcFacts (GF := GF) (cmsD d) Γ ⊢
      [∗list] m ∈ d.members, etcdAddrAt (GF := GF) m.client Γ (memberId (go!"http://" ++ m.peer) d.token) := by
  unfold clientSvcFacts
  rw [cmsD_eq, BigSepL.bigSepL_map] <;> exact .rfl

/-- **The member's names exclude a full history authority at the same name** (kept: the resources come back). -/
theorem hists_ne (γ : GName) (l : List EtcdGrove.auth.AuthState) (ids : List w64) (f : w64 → GName)
    (g : w64 → EtcdGrove.auth.AuthNames) :
    ⊢ monoListAuthOwn γ 1 l -∗ ([∗list] id ∈ ids, memberNamesShare (GF := GF) (f id) (g id)) -∗
      ⌜∀ a ∈ ids, (g a).hist ≠ γ⌝ ∗ monoListAuthOwn γ 1 l ∗
        [∗list] id ∈ ids, memberNamesShare (GF := GF) (f id) (g id) := by
  induction ids with
  | nil =>
    iintro Hγ _
    isplitr
    · ipureintro; intro a h; cases h
    iframe Hγ
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | cons x ids ih =>
    iintro Hγ Hs
    icases BigSepL.bigSepL_cons.1 $$ Hs with ⟨Hx, Hs⟩
    by_cases hx : (g x).hist = γ
    · iexfalso
      iunfold memberNamesShare at Hx
      icases Hx with ⟨-, -, Hx⟩
      iunfold authNamesFreshG at Hx
      icases Hx with ⟨Hh, -⟩
      subst hx
      iapply (monoListAuthOwn_exclusive _ [EtcdGrove.auth.bootState] l) $$ Hh Hγ
    · icases ih $$ Hγ Hs with ⟨%Hne, Hγ, Hs⟩
      isplitr
      · ipureintro
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact hx
        · exact Hne a ha
      iframe Hγ
      iapply BigSepL.bigSepL_cons.2
      iframe Hx Hs

/-- **The start's allocation of the members' lessor and auth names** (#50 F7, L4), by induction over the members'
ids (distinct): per member, `lease.lessorSlot_alloc` outside the names so far and `authNamesFreshG_alloc`, whose
history names differ from the others' by exclusivity. -/
theorem memberNames_alloc_list (ids : List w64) (hnd : ids.Nodup) :
    ⊢ |={⊤}=> ∃ (f : w64 → GName) (g : w64 → EtcdGrove.auth.AuthNames),
      ⌜(∀ a ∈ ids, ∀ b ∈ ids, f a = f b → a = b) ∧
        (∀ a ∈ ids, ∀ b ∈ ids, (g a).hist = (g b).hist → a = b)⌝ ∗
      [∗list] id ∈ ids, memberNamesShare (GF := GF) (f id) (g id) := by
  induction ids with
  | nil =>
    iintro
    imodintro
    iexists ClusterNames.lsNone, ClusterNames.auNone
    isplitr
    · ipureintro
      exact ⟨fun a h => (by cases h), fun a h => (by cases h)⟩
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | cons x ids ih =>
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.1 hnd
    iintro
    imod (ih hnd') with ⟨%f, %g, %Hfg, Hs⟩
    imod (lease.lessorSlot_alloc (GF := GF) ⊤ (ids.map f)) with ⟨%γl, %Hγl, Hl, #Hslot⟩
    imod (authNamesFreshG_alloc (GF := GF)) with Ha
    icases Ha with ⟨%γa, Ha⟩
    iunfold authNamesFreshG at Ha
    icases Ha with ⟨Hh, Ha⟩
    icases hists_ne γa.hist [EtcdGrove.auth.bootState] ids f g $$ Hh Hs with ⟨%Hne, Hh, Hs⟩
    imodintro
    iexists (fun y => if y = x then γl else f y), (fun y => if y = x then γa else g y)
    isplitr
    · ipureintro
      obtain ⟨Hf, Hg⟩ := Hfg
      have hfm : ∀ a ∈ ids, f a ≠ γl := fun a ha e => Hγl (e ▸ List.mem_map_of_mem ha)
      constructor
      · intro a ha b hb e
        have ha2 := List.mem_cons.1 ha
        have hb2 := List.mem_cons.1 hb
        dsimp only at e
        by_cases hax : a = x <;> by_cases hbx : b = x
        · rw [hax, hbx]
        · rw [if_pos hax, if_neg hbx] at e
          exact absurd e.symm (hfm b (hb2.resolve_left hbx))
        · rw [if_neg hax, if_pos hbx] at e
          exact absurd e (hfm a (ha2.resolve_left hax))
        · rw [if_neg hax, if_neg hbx] at e
          exact Hf a (ha2.resolve_left hax) b (hb2.resolve_left hbx) e
      · intro a ha b hb e
        have ha2 := List.mem_cons.1 ha
        have hb2 := List.mem_cons.1 hb
        dsimp only at e
        by_cases hax : a = x <;> by_cases hbx : b = x
        · rw [hax, hbx]
        · rw [if_pos hax, if_neg hbx] at e
          exact absurd e.symm (Hne b (hb2.resolve_left hbx))
        · rw [if_neg hax, if_pos hbx] at e
          exact absurd e (Hne a (ha2.resolve_left hax))
        · rw [if_neg hax, if_neg hbx] at e
          exact Hg a (ha2.resolve_left hax) b (hb2.resolve_left hbx) e
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hl Hh Ha]
    · simp only [ite_true]
      iunfold memberNamesShare
      iframe Hl Hslot
      iunfold authNamesFreshG
      iframe Hh Ha
    · iapply (BigSepL.bigSepL_mono (fun {k y} (hk : ids[k]? = some y) => by
        have hy : y ≠ x := fun e => hx (e ▸ List.mem_of_getElem? hk)
        simp only [hy, ite_false]
        exact .rfl)) $$ Hs

/-- **The members' names, padded** (#50 F7, L4): `lsPad`/`auPad` of `memberNames_alloc_list`'s, injective over all
of `w64`, with every member's `memberNamesShare`. -/
theorem memberNames_alloc (ids : List w64) (hnd : ids.Nodup) :
    ⊢ |={⊤}=> ∃ (ls : w64 → GName) (au : w64 → EtcdGrove.auth.AuthNames),
      ⌜(∀ a b, ls a = ls b → a = b) ∧ (∀ a b, au a = au b → a = b)⌝ ∗
      [∗list] id ∈ ids, memberNamesShare (GF := GF) (ls id) (au id) := by
  iintro
  imod (memberNames_alloc_list ids hnd) with ⟨%f, %g, %Hfg, Hs⟩
  imodintro
  iexists lsPad ids f, auPad ids g
  isplitr
  · ipureintro
    exact ⟨lsPad_inj ids f Hfg.1, auPad_inj ids g Hfg.2⟩
  iapply (BigSepL.bigSepL_mono (fun {k y} (hk : ids[k]? = some y) => by
    have hy : y ∈ ids := List.mem_of_getElem? hk
    simp only [lsPad, auPad, hy, ite_true]
    exact .rfl)) $$ Hs

/-- (I-S; WAL lead 50) **The members' floor registries**: an empty registry authority per member id (`ClusterNames.fr`,
`memberShareD`'s last conjunct). -/
theorem floorRegs_alloc (ids : List w64) (hnd : ids.Nodup) :
    ⊢ |==> ∃ fr : w64 → GName, [∗list] id ∈ ids, ghostMapAuth (GF := GF) (fr id) 1 (∅ : GMap GName Unit) := by
  induction ids with
  | nil =>
    istart
    imodintro
    iexists (fun _ => default)
    iempintro
  | cons p ps ih =>
    istart
    imod (ih (List.nodup_cons.1 hnd).2) with ⟨%fr, Hs⟩
    imod ghost_map_alloc_empty (GF := GF) (K := GName) (V := Unit) with ⟨%g₀, Hg₀⟩
    imodintro
    obtain ⟨hp, -⟩ := List.nodup_cons.1 hnd
    iexists (fun id => if id = p then g₀ else fr id)
    iapply BigSepL.bigSepL_cons.2
    simp only [ite_true]
    iframe Hg₀
    iapply (BigSepL.bigSepL_mono (fun {k x} hk => by
      have hx : x ≠ p := fun e => hp (e ▸ List.mem_of_getElem? hk)
      simp only [if_neg hx]; exact BI.entails_refl)) $$ Hs

/-- (I-W; WAL lead 52's torn flag) **The members' torn flags**: a `MonoNat` authority at 0 (clear) per member id
(`ClusterNames.tornF`, `memberShareD`'s last conjunct). -/
theorem tornFlags_alloc (ids : List w64) (hnd : ids.Nodup) :
    ⊢ |==> ∃ tf : w64 → GName, [∗list] id ∈ ids, monoNatAuthOwn (GF := GF) (tf id) 1 0 := by
  induction ids with
  | nil =>
    istart
    imodintro
    iexists (fun _ => default)
    iempintro
  | cons p ps ih =>
    istart
    imod (ih (List.nodup_cons.1 hnd).2) with ⟨%tf, Hs⟩
    imod mono_nat_own_alloc (GF := GF) 0 with ⟨%g₀, Hg₀, -⟩
    imodintro
    obtain ⟨hp, -⟩ := List.nodup_cons.1 hnd
    iexists (fun id => if id = p then g₀ else tf id)
    iapply BigSepL.bigSepL_cons.2
    simp only [ite_true]
    iframe Hg₀
    iapply (BigSepL.bigSepL_mono (fun {k x} hk => by
      have hx : x ≠ p := fun e => hp (e ▸ List.mem_of_getElem? hk)
      simp only [if_neg hx]; exact BI.entails_refl)) $$ Hs

theorem tornFlags_members (c : ClusterNames) (d : Deployment) :
    ([∗list] id ∈ d.ids, monoNatAuthOwn (GF := GF) (c.tornF id) 1 0) ⊢
      [∗list] m ∈ d.members, monoNatAuthOwn (GF := GF) (c.tornF (memberId (go!"http://" ++ m.peer) d.token)) 1 0 := by
  rw [show d.ids = d.members.map (fun m => memberId (go!"http://" ++ m.peer) d.token) from rfl,
    BigSepL.bigSepL_map] <;> exact .rfl

theorem floorRegs_members (c : ClusterNames) (d : Deployment) :
    ([∗list] id ∈ d.ids, ghostMapAuth (GF := GF) (c.fr id) 1 (∅ : GMap GName Unit)) ⊢
      [∗list] m ∈ d.members, ghostMapAuth (GF := GF) (c.fr (memberId (go!"http://" ++ m.peer) d.token)) 1
        (∅ : GMap GName Unit) := by
  rw [show d.ids = d.members.map (fun m => memberId (go!"http://" ++ m.peer) d.token) from rfl,
    BigSepL.bigSepL_map] <;> exact .rfl

theorem names_members (c : ClusterNames) (d : Deployment) :
    ([∗list] id ∈ d.ids, memberNamesShare (GF := GF) (c.ls id) (c.au id)) ⊢
      [∗list] m ∈ d.members, memberNamesShare (GF := GF) (c.ls (memberId (go!"http://" ++ m.peer) d.token))
        (c.au (memberId (go!"http://" ++ m.peer) d.token)) := by
  rw [show d.ids = d.members.map (fun m => memberId (go!"http://" ++ m.peer) d.token) from rfl,
    BigSepL.bigSepL_map] <;> exact .rfl

/-- **Every member's share** (`memberShareD`) from the cluster's facts, the peer facts, the members' slices and their
client address facts, at names `c` the allocation made true (`ClusterOk`) and a compactor slot the deployment's
configuration meets. -/
theorem memberShares_of_at (Addr : ClusterNames → GoString → w64 → IProp GF)
    [∀ c a i, Persistent (Addr c a i)] (d : Deployment) (boot : List LogEntry) (c : ClusterNames) (lm : lease.Mode)
    (cret : Nat) (Hok : ClusterOk c (distPs d) boot lm cret d.ids d.cfg.auth)
    (Hcmp : v3compactor.bootCfg d.cfg.compactorMode d.cfg.retention cret) (Hinj : c.NamesInj) :
    ⊢ clusterFactsOf (GF := GF) c d.cfg.auth -∗ peerAddrFactsAt (GF := GF) c.net (dirD d) c.γ c.γk (cmsD d) -∗
      ([∗list] id ∈ d.ids, memberSliceOf (GF := GF) c d.ids (distPs d) (distCtxs d) (LogEntry.toEntries boot 0) id) -∗
      ([∗list] n ∈ cmsD d, Addr c n.client n.id) -∗
      ([∗list] id ∈ d.ids, memberNamesShare (GF := GF) (c.ls id) (c.au id)) -∗
      ([∗list] id ∈ d.ids, ghostMapAuth (GF := GF) (c.fr id) 1 (∅ : GMap GName Unit)) -∗
      ([∗list] id ∈ d.ids, monoNatAuthOwn (GF := GF) (c.tornF id) 1 0) -∗
      [∗list] i ↦ _m ∈ d.members, memberShareD (GF := GF) c lm d (distPs d) (distCtxs d) boot i
        (Addr c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0))) := by
  iintro #Hcf #Hpf Hsl #Hcs Hnm Hfr Htf
  ihave Hsl := slices_members c d (distPs d) (distCtxs d) (LogEntry.toEntries boot 0) $$ Hsl
  ihave Hnm := names_members c d $$ Hnm
  ihave Hfr := floorRegs_members c d $$ Hfr
  ihave Htf := tornFlags_members c d $$ Htf
  ihave #Hcs' : [∗list] m ∈ d.members, Addr c m.client (memberId (go!"http://" ++ m.peer) d.token) $$ []
  · iExactEq Hcs
    rw [cmsD_eq, BigSepL.bigSepL_map]
  ihave Hb : [∗list] m ∈ d.members,
      (memberSliceOf (GF := GF) c d.ids (distPs d) (distCtxs d) (LogEntry.toEntries boot 0)
          (memberId (go!"http://" ++ m.peer) d.token) ∗
        Addr c m.client (memberId (go!"http://" ++ m.peer) d.token)) $$ [Hsl]
  · iapply BigSepL.bigSepL_sep_eqv.2
    isplitl [Hsl]
    · iexact Hsl
    · iexact Hcs'
  ihave Hb := BigSepL.bigSepL_sep_eqv.2 $$ [Hb Hnm]
  · isplitl [Hb]
    · iexact Hb
    · iexact Hnm
  ihave Hb := BigSepL.bigSepL_sep_eqv.2 $$ [Hb Hfr]
  · isplitl [Hb]
    · iexact Hb
    · iexact Hfr
  ihave Hb := BigSepL.bigSepL_sep_eqv.2 $$ [Hb Htf]
  · isplitl [Hb]
    · iexact Hb
    · iexact Htf
  iapply (BigSepL.bigSepL_impl (Ψ := fun k _ => memberShareD (GF := GF) c lm d (distPs d) (distCtxs d) boot k
    (Addr c (d.members.getD k ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD k (W64 0))))) $$ Hb
  imodintro
  iintro %k %m %hk Hx
  icases Hx with ⟨⟨⟨⟨Hs, #Ha⟩, Hn⟩, Hfr⟩, Htf⟩
  obtain ⟨hid, hcl⟩ := members_getD_ids d k m hk
  iunfold memberShareD
  rw [hid, hcl]
  iexists cret
  isplitr
  · ipureintro
    exact ⟨Hok, Hcmp, Hinj⟩
  iframe Hs Hn Hfr Htf
  iframe #

/-- Forget the auth-on arm of a two-mode resource. -/
theorem ite_drop_left (b : Bool) (P Q : IProp GF) : (if b then P else Q) ⊢ if b then iprop(True) else Q := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> first | exact .rfl | exact BI.true_intro

/-- **The members' lessor slots, kept with their names' shares** (persistent: `lease.lessorSlot`). -/
theorem lessorSlots_of (ids : List w64) (ls : w64 → GName) (au : w64 → EtcdGrove.auth.AuthNames) :
    ([∗list] id ∈ ids, memberNamesShare (GF := GF) (ls id) (au id)) ⊢
      ([∗list] id ∈ ids, memberNamesShare (GF := GF) (ls id) (au id)) ∗
        [∗list] id ∈ ids, lease.lessorSlot (GF := GF) (ls id) := by
  refine .trans (BigSepL.bigSepL_mono (Ψ := fun _ id => iprop(memberNamesShare (GF := GF) (ls id) (au id) ∗
    lease.lessorSlot (GF := GF) (ls id))) (fun {k y} _ => ?_)) BigSepL.bigSepL_sep_eqv.1
  unfold memberNamesShare
  iintro ⟨Ha, #Hsl, Hf⟩
  isplitl [Ha Hf]
  · iframe
    iexact Hsl
  · iexact Hsl

/-- **The cluster's start at the members' shares, at the lease mode `lm` and the retention `cret`**
(see the file header; F8, `notes/etcd-dist-plan.md` §27.2 step 2): for a well-formed deployment `d` at the bootstrap log
`boot` (`BootFacts`), a compaction mode and retention the deployment's compactor slot admits (`v3compactor.bootCfg`)
and, with auth on, no compaction, from the protocol registry and every member's addresses (`Member.addrs`) unset, the
cluster's names `c` (their KV start log the empty one, their lease mode `lm`, their retention `cret`,
their lessor and auth names injective), the cluster's persistent facts (`clusterFactsOf`: with auth off its KV invariant
`kvInv ⟨c.γ, [], 0⟩ c.γk`, `kvInv_of_clusterFacts`), with auth on (F7 S13) the KV names' raft log raft's
(`c.γk.rlog = c.γ.log`) and the client's `etcdKV` and auth history view at the start, with auth off the client's
`etcdKV` at the boot state (#90, step 3: in every lease mode), every member's lessor slot, every member's client address fact at the view `c.view d.cfg.auth`, and every
member's share. At the KV names' clock name `clk` (`clusterAllocNC`'s, first in the post; session 17, #90 P3: the
lease-timing start passes its clock mirror's, `leasetiming.clusterStartDC_tie`, `ClusterStartClock.lean`). -/
theorem clusterStartDCK_at (d : Deployment) (Addr : ClusterNames → GoString → w64 → IProp GF)
    [∀ c a i, Persistent (Addr c a i)] (hset : addrsSet.law d Addr) (Hd : d.WellFormed) (boot : List LogEntry) (Hbf : BootFacts d boot)
    (Hrb : receiptBound GF ≤ 2 ^ 60) (lm : lease.Mode) (hap : lm = .revocable → leaseIdsApart d.ids)
    (cret : Nat) (Hcmp : v3compactor.bootCfg d.cfg.compactorMode d.cfg.retention cret)
    (Hon : d.cfg.auth = true → cret = 0) (clk : GName)
    -- (#90, the promise ghost's S3b) the KV names' lease timing names and constants (`KVNames.lt`), the caller's
    (lt : LeaseTimeNames := {})
    -- (pg4) at every deployment's constants (`ClusterOk`'s `kvLtOk`)
    (Hltd : lt.D = ({} : LeaseTimeNames).D ∧ lt.mt = ({} : LeaseTimeNames).mt := by exact ⟨rfl, rfl⟩) :
    -- (#90 pg26, S7a) the start's guarded clock mirror at `clk` (`clusterAllocNC`'s)
    ⊢ (⌜lm = .revocable⌝ -∗ leasetiming.clockTieXc clk) -∗
      regCtx -∗ ([∗list] a ∈ d.members.flatMap Member.addrs, addrUnset a) ={⊤}=∗
      ∃ c : ClusterNames, ⌜c.γ.vs = distPs d ∧ c.γ.cl.leaderIds = GMap.listToSet (distPs d)⌝ ∗
        ⌜c.γk.clk = clk⌝ ∗ ⌜c.γk.lt.D = lt.D ∧ c.γk.lt.mt = lt.mt⌝ ∗ ⌜c.γk.log0 = [[], []] ∧ c.γk.lm = lm ∧ c.γk.cret = cret ∧ c.NamesInj⌝ ∗
        clusterFactsOf (GF := GF) c d.cfg.auth ∗
        -- (F7 S13) with auth on, the KV names' raft log raft's, the client's `etcdKV` and auth history view at
        -- the start (`clusterAllocN`'s auth arm)
        (if d.cfg.auth then
          iprop(⌜c.γk.rlog = c.γ.log⌝ ∗
            etcdKV c.γk (kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
            authHistView c.γk [srvAuthSt0])
        else etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
        -- (#102 item 16) the right to disarm, unspent
        disarmPend c.γk ∗
        ([∗list] n ∈ cmsD d, Addr c n.client n.id) ∗
        ([∗list] id ∈ d.ids, lease.lessorSlot (GF := GF) (c.ls id)) ∗
        [∗list] i ↦ _m ∈ d.members, memberShareD (GF := GF) c lm d (distPs d) (distCtxs d) boot i
          (Addr c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0))) := by
  have Hbc : BootCore (distPs d) (distCtxs d) boot := Hbf
  obtain ⟨hne, -, -, hlen, -⟩ := Hd.members
  have hperm : (distPs d).Perm d.ids := (BootGoD.of_wf Hd).perm
  obtain ⟨m0, ms, hm0⟩ : ∃ m0 ms, d.members = m0 :: ms := by
    cases h : d.members with
    | nil => exact absurd h hne
    | cons m0 ms => exact ⟨m0, ms, rfl⟩
  have hid0 : memberId (go!"http://" ++ m0.peer) d.token ∈ d.ids := by
    simp [Deployment.ids, hm0]
  have hbl : boot.length ≤ 1000 := by
    rw [Hbc.boot.1, hperm.length_eq]
    simp only [Deployment.ids, List.length_map]
    unfold typed.maxMembers at hlen
    exact hlen
  iintro #Htie #Hreg Hs
  ihave Hs := addrs_members d.members $$ Hs
  ihave Hs := BigSepL.bigSepL_sep_eqv.1 $$ Hs
  icases Hs with ⟨Hp, Hs⟩
  ihave Hp := peers_cms d $$ Hp
  imod (clusterAllocNC (GF := GF) d.ids (distPs d) hperm _ hid0 (distCtxs d) boot Hbc (by omega) (by omega)
      lm hap cret d.cfg.auth Hon clk lt (by rw [Hltd.1]; decide)) $$ Htie
    with ⟨%γ, %γk, %issued, %cnt, %wn, %fs, %gen, %idx, %cok, %rev, %reg, %Hids, %Hclk, %Hlt, %Hγ, #Hf, Hsl, Hspr, Hdar, Hetcd⟩
  imod (memberNames_alloc (GF := GF) d.ids Hd.idsNodup.1) with ⟨%ls, %au, %Hinj, Hnm⟩
  imod (floorRegs_alloc (GF := GF) d.ids Hd.idsNodup.1) with ⟨%fr, Hfr⟩
  imod (tornFlags_alloc (GF := GF) d.ids Hd.idsNodup.1) with ⟨%tf, Htf⟩
  imod (peersAt_start (dirD d) γ γk (cmsD d)) $$ Hreg Hp with ⟨%gr, #Hpf⟩
  imod (hset ⟨γ, γk, issued, cnt, wn, fs, gen, idx, cok, rev, reg, ls, au, gr, fr, tf⟩)
    $$ Hreg Hs with #Hcs
  imodintro
  iexists ⟨γ, γk, issued, cnt, wn, fs, gen, idx, cok, rev, reg, ls, au, gr, fr, tf⟩
  isplitr
  · ipureintro; exact ⟨Hγ.1, Hids⟩
  isplitr
  · ipureintro; exact Hclk
  isplitr
  · ipureintro; exact Hlt
  isplitr
  · ipureintro
    exact ⟨Hγ.2.2.2.2.2.1, Hγ.2.2.2.2.2.2.2.2.2.2.2.1, Hγ.2.2.2.2.2.2.2.2.2.2.1, Hinj⟩
  isplitr
  · iexact Hf
  isplitl [Hetcd]
  · iexact Hetcd
  isplitl [Hdar]
  · iexact Hdar
  isplitr
  · iexact Hcs
  ihave Hnm := lessorSlots_of (GF := GF) d.ids ls au $$ Hnm
  icases Hnm with ⟨Hnm, #Hsl8⟩
  isplitr
  · iexact Hsl8
  have Hok : ClusterOk ⟨γ, γk, issued, cnt, wn, fs, gen, idx, cok, rev, reg, ls, au, gr, fr, tf⟩ (distPs d) boot lm cret
      d.ids d.cfg.auth := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := Hγ
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      by unfold kvLtOk; exact ⟨(kvLtOk_of_eq Hlt).1.trans Hltd.1, (kvLtOk_of_eq Hlt).2.trans Hltd.2⟩⟩
  -- (#90 pg13) each member's slice with its registration right (`memberSliceOf`)
  ihave Hsl := BigSepL.bigSepL_sep_eqv.2 $$ [Hsl Hspr]
  · isplitl [Hsl]
    · iexact Hsl
    · iexact Hspr
  iapply (memberShares_of_at Addr d boot ⟨γ, γk, issued, cnt, wn, fs, gen, idx, cok, rev, reg, ls, au, gr, fr, tf⟩ lm cret Hok Hcmp
    Hinj) $$ Hf Hpf Hsl Hcs Hnm Hfr Htf

theorem clusterStartDCK (d : Deployment) (Hd : d.WellFormed) (boot : List LogEntry) (Hbf : BootFacts d boot)
    (Hrb : receiptBound GF ≤ 2 ^ 60) (lm : lease.Mode) (hap : lm = .revocable → leaseIdsApart d.ids)
    (cret : Nat) (Hcmp : v3compactor.bootCfg d.cfg.compactorMode d.cfg.retention cret)
    (Hon : d.cfg.auth = true → cret = 0) (clk : GName)
    -- (#90, the promise ghost's S3b) the KV names' lease timing names and constants (`KVNames.lt`), the caller's
    (lt : LeaseTimeNames := {})
    -- (pg4) at every deployment's constants (`ClusterOk`'s `kvLtOk`)
    (Hltd : lt.D = ({} : LeaseTimeNames).D ∧ lt.mt = ({} : LeaseTimeNames).mt := by exact ⟨rfl, rfl⟩) :
    -- (#90 pg26, S7a) the start's guarded clock mirror at `clk` (`clusterAllocNC`'s)
    ⊢ (⌜lm = .revocable⌝ -∗ leasetiming.clockTieXc clk) -∗
      regCtx -∗ ([∗list] a ∈ d.members.flatMap Member.addrs, addrUnset a) ={⊤}=∗
      ∃ c : ClusterNames, ⌜c.γk.clk = clk⌝ ∗ ⌜c.γk.lt.D = lt.D ∧ c.γk.lt.mt = lt.mt⌝ ∗ ⌜c.γk.log0 = [[], []] ∧ c.γk.lm = lm ∧ c.γk.cret = cret ∧ c.NamesInj⌝ ∗
        clusterFactsOf (GF := GF) c d.cfg.auth ∗
        -- (F7 S13) with auth on, the KV names' raft log raft's, the client's `etcdKV` and auth history view at
        -- the start (`clusterAllocN`'s auth arm)
        (if d.cfg.auth then
          iprop(⌜c.γk.rlog = c.γ.log⌝ ∗
            etcdKV c.γk (kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
            authHistView c.γk [srvAuthSt0])
        else etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
        -- (#102 item 16) the right to disarm, unspent
        disarmPend c.γk ∗
        clientSvcFacts (cmsD d) (c.view d.cfg.auth) ∗
        ([∗list] id ∈ d.ids, lease.lessorSlot (GF := GF) (c.ls id)) ∗
        [∗list] i ↦ _m ∈ d.members, memberShareD (GF := GF) c lm d (distPs d) (distCtxs d) boot i := by
  have h := clusterStartDCK_at d (withHealth d noFloor fun c a mid => etcdAddrAt (GF := GF) a (c.view d.cfg.auth) mid)
    (addrsSet_withHealth d Hd.idsNodup.1 noFloor _ fun c => clientsAt_start (GF := GF) (c.view d.cfg.auth)) Hd boot Hbf
    Hrb lm hap cret Hcmp Hon clk lt Hltd
  iintro Htie #Hreg Hs
  imod h $$ Htie Hreg Hs with ⟨%c, -, H1, H2, H3, Hf, Hkv, Hdar, Hcs, H⟩
  imodintro
  iexists c
  iunfold clientSvcFacts
  iframe H1 H2 H3 Hf Hkv Hdar H
  iapply withHealth_addrs d noFloor (fun c a mid => etcdAddrAt (GF := GF) a (c.view d.cfg.auth) mid) c $$ Hcs

/-- **The cluster's start** (`clusterStartDCK`'s, see its docstring, at clock name `0`). (#90 pg26, S7a) Not in the
revocable mode, which needs the clock tie's mirror (`leasetiming.clusterStartDC_tie`, the revocable starts'). -/
theorem clusterStartDC (d : Deployment) (Hd : d.WellFormed) (boot : List LogEntry) (Hbf : BootFacts d boot)
    (Hrb : receiptBound GF ≤ 2 ^ 60) (lm : lease.Mode) (hap : lm = .revocable → leaseIdsApart d.ids)
    (cret : Nat) (Hcmp : v3compactor.bootCfg d.cfg.compactorMode d.cfg.retention cret)
    (Hon : d.cfg.auth = true → cret = 0) (hnr : lm ≠ .revocable := by exact fun h => nomatch h) :
    ⊢ regCtx -∗ ([∗list] a ∈ d.members.flatMap Member.addrs, addrUnset a) ={⊤}=∗
      ∃ c : ClusterNames, ⌜c.γk.log0 = [[], []] ∧ c.γk.lm = lm ∧ c.γk.cret = cret ∧ c.NamesInj⌝ ∗
        clusterFactsOf (GF := GF) c d.cfg.auth ∗
        -- (F7 S13) with auth on, the KV names' raft log raft's, the client's `etcdKV` and auth history view at
        -- the start (`clusterAllocN`'s auth arm)
        (if d.cfg.auth then
          iprop(⌜c.γk.rlog = c.γ.log⌝ ∗
            etcdKV c.γk (kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
            authHistView c.γk [srvAuthSt0])
        else etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
        -- (#102 item 16) the right to disarm, unspent
        disarmPend c.γk ∗
        clientSvcFacts (cmsD d) (c.view d.cfg.auth) ∗
        ([∗list] id ∈ d.ids, lease.lessorSlot (GF := GF) (c.ls id)) ∗
        [∗list] i ↦ _m ∈ d.members, memberShareD (GF := GF) c lm d (distPs d) (distCtxs d) boot i := by
  iintro #Hreg Hs
  ihave #Htie := leasetiming.clockTieXc_nonRev (GF := GF) lm hnr 0
  imod (clusterStartDCK d Hd boot Hbf Hrb lm hap cret Hcmp Hon 0) $$ Htie Hreg Hs with ⟨%c, -, -, H⟩
  imodintro
  iexists c
  iexact H

/-- **The cluster's facts give its KV invariant** with auth off (`kvInv` is `kvInv`): what the compact
workload's share takes (`compactShare`'s `kvInv γr Γ.kv`). -/
theorem kvInv_of_clusterFacts (c : ClusterNames) :
    clusterFactsOf (GF := GF) c false ⊢ kvInv (GF := GF) ⟨c.γ, [], W64 0⟩ c.γk := by
  unfold clusterFactsOf clusterFacts
  iintro ⟨-, -, -, -, -, H, -⟩
  iexact H

/-- **The cluster's start at the members' shares, at the lease mode `lm`** (`clusterStartDC` at the compaction
setting `compactorCfg_of_wf_auth` chooses; see the file header): for a well-formed deployment `d` at the
bootstrap log `boot` (`BootFacts`), from the protocol registry and every member's addresses (`Member.addrs`) unset,
the cluster's names `c` (their KV start log the empty one, their lease mode `lm`, their lessor and auth names
injective), with auth off the client's `etcdKV` at the boot state (#90: in every lease mode), every member's lessor slot,
every member's client address fact at the view `c.view d.cfg.auth`, and every member's share. The cluster is allocated
in the deployment's auth mode (#50 F7 S2 step 4; with auth on the compactor off, `compactorCfg_of_wf_auth`). -/
theorem clusterStartDL (d : Deployment) (Hd : d.WellFormed) (boot : List LogEntry) (Hbf : BootFacts d boot)
    (Hrb : receiptBound GF ≤ 2 ^ 60) (lm : lease.Mode) (hap : lm = .revocable → leaseIdsApart d.ids)
    -- (#90 pg26, S7a) not revocable (`clusterStartDC`'s)
    (hnr : lm ≠ .revocable := by exact fun h => nomatch h) :
    ⊢ regCtx -∗ ([∗list] a ∈ d.members.flatMap Member.addrs, addrUnset a) ={⊤}=∗
      ∃ c : ClusterNames, ⌜c.γk.log0 = [[], []] ∧ c.γk.lm = lm ∧ c.NamesInj⌝ ∗
        (if d.cfg.auth then iprop(True) else
          etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
        clientSvcFacts (cmsD d) (c.view d.cfg.auth) ∗
        ([∗list] id ∈ d.ids, lease.lessorSlot (GF := GF) (c.ls id)) ∗
        [∗list] i ↦ _m ∈ d.members, memberShareD (GF := GF) c lm d (distPs d) (distCtxs d) boot i := by
  obtain ⟨cret, Hcmp, Hon⟩ := compactorCfg_of_wf_auth Hd
  iintro #Hreg Hs
  imod (clusterStartDC d Hd boot Hbf Hrb lm hap cret Hcmp Hon hnr) $$ Hreg Hs
    with ⟨%c, %Hc, -, Hetcd, -, #Hcs, #Hsl, Hms⟩
  ihave Hetcd := ite_drop_left d.cfg.auth _ _ $$ Hetcd
  imodintro
  iexists c
  isplitr
  · ipureintro
    exact ⟨Hc.1, Hc.2.1, Hc.2.2.2⟩
  iframe Hetcd Hms
  iframe #

/-- **The cluster's start at the members' shares, lease mode `none`, auth off** (`clusterStartDL` at `.none`): the
client's `etcdKV` at the boot state. -/
theorem clusterStartD (d : Deployment) (Hd : d.WellFormed) (boot : List LogEntry) (Hbf : BootFacts d boot)
    (Hrb : receiptBound GF ≤ 2 ^ 60) (Hauth : d.cfg.auth = false) :
    ⊢ regCtx -∗ ([∗list] a ∈ d.members.flatMap Member.addrs, addrUnset a) ={⊤}=∗
      ∃ c : ClusterNames, ⌜c.γk.log0 = [[], []]⌝ ∗
        etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) ∗
        clientSvcFacts (cmsD d) c.view ∗
        [∗list] i ↦ _m ∈ d.members, memberShareD (GF := GF) c .none d (distPs d) (distCtxs d) boot i := by
  iintro #Hreg Hs
  imod (clusterStartDL d Hd boot Hbf Hrb .none (fun h => nomatch h)) $$ Hreg Hs
    with ⟨%c, %Hc, Hetcd, #Hcs, -, Hms⟩
  isimp only [Hauth, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at Hetcd
  imodintro
  iexists c
  isplitr
  · ipureintro; exact Hc.1
  isplitl [Hetcd]
  · iexact Hetcd
  isplitr
  · iExactEq Hcs; rw [Hauth]
  iexact Hms

end start

end etcd_dist
end EtcdGrove
end Perennial

end
