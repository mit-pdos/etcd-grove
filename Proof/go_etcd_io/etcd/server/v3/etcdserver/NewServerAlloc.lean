/-
**The ghost allocations `NewServer.spec` takes** (item 9, point 7, 2026-10-18; the cluster's and
the members', stage M4 of D21, 2026-10-19): what the adequacy example's `Main` allocates before
calling `NewServer`. Lean-first (no Rocq counterpart).

**The cluster's, once** (D21e (A), stage M4: until then one server owned them):
* `srvBootClient` / `srvRaftBoot_alloc`: **a new cluster's raft ghost state, for the servers**:
  `ownRaftGhost_alloc_boot` with the servers' continuation, which allocates the KV state's
  variable and the KV invariant at the bootstrap log (`kvInv_alloc_boot`, from the client's half of
  raft's committed log `rLog γ bootLog`) inside the continuation, at the cluster's KV names (no
  member's read names: a member's are its own, `srvMemberBoot_alloc`), and builds raft's standing
  update `noopAu` from it (`kv_noop_au`, `srvNoopAu_to_noopAu_of`). Its output (`srvBootOut`):
  `kvInv`, the client's `etcdKV` at the bootstrap log's model and the fresh-token authorities.
* `srvClusterBoot_alloc`: that, with the cluster's claims (`idCluster_alloc`, under the pure
  premise that the members' ids' 16 low bits are distinct and not `0`: D21e (A),
  `nonissues/etcd-request-id-member-prefix.md`), the proposals' mint (`srvPropMint`), the read
  contexts (`srvRdCtxInv`), and each member's share: its prefix's entry of the claims and `2 ^ 48`
  of raft's read credits (fewer than `2 ^ 16` members, from the premise).

**A member's** (`srvMemberBoot_alloc`): its read names at the cluster's KV names (the KV invariant
reads only those, `kvInv_congr`), its wait slots (`idShare`), and the names chosen before the
call (`newServerNames_alloc`: the store's index names, its certificate map, the revisions' map).

**`NewServer.spec`'s premises** (D19g (a), 2026-10-18): `NewServer.spec` takes `kvInv ρ.rd.raft
ρ.rd.kv` and `srvReadNamesFreshNK ρ.rd` (`InvBuild.lean`); until then it took `rLog γ bootLog`
owned and allocated `kvInv` itself, which no caller could meet: raft's allocation needs `noopAu`
from its continuation, which only an invariant holding `rLog` gives.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildAlloc
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVStoreApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.DirFresh
public import Proof.go_etcd_io.raft.v3.NodeStartAt
public import Proof.go_etcd_io.etcd.pkg.v3.idutil.IdMember

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

end alloc

section allocG1
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The fresh names chosen before `NewServer`** (D13a) but raft's, the read names and (since
stage M4) the id generator's: the server's names of the store's state (fresh at the empty history,
`srvApi.newServerStoreFreshA`; R6, 2026-11-07, the `lean` merge: until then mvcc's index names,
`mvcc.idxFresh`), its certificate map and the revisions' map. -/
theorem newServerNames_alloc :
    ⊢ |==> ∃ (γs : srvApi.KVSNames) (cok rev : GName),
      srvApi.newServerStoreFreshA (GF := GF) γs ∗
      ghostMapAuth cok 1 (∅ : GMap w64 mvcc.Log) ∗ ghostMapAuth rev 1 (∅ : GMap w64 Unit) := by
  istart
  imod ghostVar_alloc (GF := GF) ((([[], []] : mvcc.Log), (none : Option (List mvcc.Change))))
    with ⟨%gst, Hst⟩
  imod ghostVar_alloc (GF := GF) (-1 : Int) with ⟨%gcr, Hcr⟩
  imod mono_list_own_alloc (GF := GF) ([[], []] : mvcc.Log) with ⟨%gsl, Hsl, -⟩
  imod mono_list_own_alloc (GF := GF) ([[], []] : mvcc.Log) with ⟨%gnl, Hnl, -⟩
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := mvcc.Log) with ⟨%cok, Hcok⟩
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Unit) with ⟨%rev, Hrev⟩
  imodintro
  iexists ⟨gst, gcr, gsl, gnl⟩, cok, rev
  iframe Hcok Hrev
  iunfold srvApi.newServerStoreFreshA
  iframe

end allocG1

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]


/-- The client's `etcdKV` reads only the state's variable. -/
theorem etcdKV_congr (γk γk' : KVNames) (h : γk.st = γk'.st) (σ : KVState) :
    etcdKV (GF := GF) γk σ = etcdKV γk' σ := by
  unfold etcdKV; rw [h]

/-- The proposals' mint reads only the claims' map. -/
theorem srvPropMint_congr (γs : ServerRaftNames) (γi γi' : IdNames) (h : γi.issued = γi'.issued) :
    srvPropMint (GF := GF) γs γi = srvPropMint γs γi' := by
  unfold srvPropMint idClaimAny; rw [h]

/-- A list whose image is without repeats is without repeats. -/
theorem nodup_of_map {α β : Type} (f : α → β) : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.2 ⟨fun ha => h.1 (List.mem_map_of_mem ha), nodup_of_map f h.2⟩

end alloc

section allocG1
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- (2026-10-26, D22 J2, R-loc) **The members' snapshot directories, allocated empty**, before
the server's raft names (which name them, `SrvRaft.snapLoc`; raft's `reSnapLoc` until 2026-10-27):
one ghost map `index ↦ ()` per member of `ps` (distinct), each member's authority (what
`NewServer`'s `snapDir_init` takes). -/
theorem snapDirs_alloc : ∀ (ps : List w64), ps.Nodup →
    ⊢ |==> ∃ sl : w64 → Option GName,
      [∗list] id ∈ ps, ∃ γd : GName, ⌜sl id = some γd⌝ ∗
        ghostMapAuth (GF := GF) γd 1 (∅ : GMap w64 Unit)
  | [], _ => by
    istart
    imodintro
    iexists (fun _ => none)
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
    itrivial
  | a :: ps, hnd => by
    have hna : a ∉ ps := (List.nodup_cons.1 hnd).1
    istart
    imod (snapDirs_alloc ps (List.nodup_cons.1 hnd).2) with ⟨%sl, Hs⟩
    imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Unit) with ⟨%γa, Ha⟩
    imodintro
    iexists (fun x => if x = a then some γa else sl x)
    iapply BigSepL.bigSepL_cons.2
    isplitl [Ha]
    · iexists γa
      iframe Ha
      ipureintro; simp
    iapply (BigSepL.bigSepL_mono (PROP := IProp GF) (fun {k x} hk => ?_)) $$ Hs
    have hx : x ≠ a := fun h => hna (h ▸ List.mem_of_getElem? hk)
    iintro ⟨%γd, %h, H⟩
    iexists γd
    iframe H
    ipureintro; simp [hx, h]

/- (2026-10-30, the repair) `readCredits_members` is gone with raft's read credits. -/

end allocG1

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The node API's bootstrap log, as the server's entries, is the node API's log. -/
theorem bootEntries_toLE (boot : List LogEntry) :
    (bootEntries (LogEntry.toEntries boot 0)).map EntryModel.toLE = boot := by
  apply List.ext_getElem?
  intro n
  unfold bootEntries LogEntry.toEntries
  simp only [List.map_map, List.getElem?_map, List.getElem?_mapIdx]
  cases boot[n]? <;> rfl

end alloc

section allocG2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- (etcd-dist D7, 2026-11-23) **`srvClusterBoot_alloc` over the global ghost state**: without
`proto.Marshal`'s contract, each member's `nodeBootG`, and each prefix's names (`idPfxTok`). **A new
cluster's resources, for the servers** (D21e (A), stage M4; 2026-10-27: over raft's
node API; see the file header): a static cluster of the peers `ps` from the bootstrap log `boot`
(`cluster_alloc` with leader transfer off and no snapshot's data vouched for), the server's raft
names over it (`srvLogInv_alloc`, at the `MemoryStorage` registry `reg` and the members' snapshot
directories) with the server's raft invariant (`srvRaftLogInv`: the cluster's kind, its allocation
`readyFits`, started from the bootstrap log), the KV
invariant at the bootstrap log (`kvInv_alloc_boot`), the cluster's claims at the claimers' facts
`Φs` (the caller's: a member's at its prefix), with the reserved id `0`, the proposals' mint, the
read contexts, and each member's share: its prefix's entry of the claims (2026-10-30: no read credits), the
its boot token and its snapshot directory. The pure premises (D21e (A),
`nonissues/etcd-request-id-member-prefix.md`): the members' ids' 16 low bits are distinct and not
`0`; every bootstrap conf change of id `0`, one `applyConfChange` takes (`ccBootOk`). (The lease-grant
plan's 2.3, the user's (C):) in a cluster that grants leases (`lg`), the KV invariant takes the KV
state's ghost variable whole and no client's `etcdKV` is returned; at `lg = false` as before.
(2026-11-09, raft-entsize [r3a]/[r3a']: the boot premises as one `BootCore`, which adds the bound
on the boot entries, `bootDataOk`, from which (2026-11-10) the allocation passes `maxData = some 2^30`.) -/
theorem srvClusterBoot_allocG (ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry)
    (xs : w64 → GName) (reg : GName)
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61)
    (Hbc : BootCore ps ctxs boot) (Hnd : ps.Nodup) (Hne : ps ≠ []) (Hnz : W64 0 ∉ ps) (cmp : Bool) (cret : Nat := 0) (lm : lease.Mode := .none) (gp : w64 := 0)
    -- (lease-mono3 step 2, 2026-11-14) the cluster's grant prefixes `gps`, with the prefix `gp`
    -- among them and distinct after `LeaseGrant`'s mask in the revocable mode (`kvPfxOk`)
    (gps : List w64 := [gp])
    (hgps : lm = .revocable → gp ∈ gps ∧ (gps.map (· &&& leaseIdMask)).Nodup :=
      by first | exact fun h => nomatch h | exact fun _ => ⟨List.mem_singleton_self _, (by simp)⟩)
    -- (auth-lease S4, D-k) raft's no-snapshot mode, the caller's choice (`cluster_alloc_ns`'s)
    (ns : Bool := false) :
    ⊢ |={⊤}=> ∃ (γ : SrvRaft) (issued cnt wn fs gen : GName) (γk : KVNames),
        ⌜γ.vs = ps ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧ γ.boot = LogEntry.toEntries boot 0 ∧ γ.reg = reg ∧
          γk.c0 = W64 0 ∧ γk.ch0 = apply.alarmChain false false false ∧ γk.log0 = [[], []] ∧
          γk.ids.issued = issued ∧ γk.ids.cnt = cnt ∧ γk.ids.wn = wn ∧ γk.ids.fs = fs ∧ γk.ids.gen = gen ∧
          γk.cmp = cmp ∧ γk.cret = cret ∧ γk.lm = lm ∧ γk.ids.pfx = gp ∧ γk.gps = gps⌝ ∗
        -- (auth-lease S4, D-k) in raft's no-snapshot mode exactly when `ns` (`cluster_alloc_ns`'s;
        -- until then `¬ clusterNoSnap γ.cl`, the `ns = false` instance)
        ⌜clusterNoSnap γ.cl ↔ ns = true⌝ ∗
        srvRaftLogInv (⟨γ, [], W64 0⟩ : ServerRaftNames) ∗
        kvInv ⟨γ, [], W64 0⟩ γk ∗
        (if γk.lg then iprop(True) else etcdKV γk (kvModelSt γk (bootEntries γ.boot))) ∗
        idClusterInv issued cnt wn fs gen srvFloorFacts ∗ (W64 0) ↪[issued]□ (none : Option IdClaimV) ∗
        srvPropMint ⟨γ, [], W64 0⟩ γk.ids ∗ srvRdCtxInv ⟨γ, [], W64 0⟩ issued ∗
        ([∗list] id ∈ ps, ((idPfxOf (W16 (uint.Z id)), 0) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗
          idKeyFactAt fs (idPfxOf (W16 (uint.Z id)), 0) (xs (idPfxOf (W16 (uint.Z id)))) ∗
          -- (2026-11-01, durability layer 4) with its durable state at `RaftState.init` and its
          -- vacant id (`cluster_alloc`'s, `StartNode`'s premises)
          (nodeBootG γ.cl srvClusterN ps ctxs id (LogEntry.toEntries boot 0) ∗
            raftState γ.cl id RaftState.init ∗ nodeVacant γ.cl id) ∗
          -- (2026-10-26, D22 J2) and its snapshot directory, empty (`SrvRaft.snapLoc`)
          ∃ γd : GName, ⌜γ.snapLoc id = some γd⌝ ∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit))) ∗
        -- (linkv-txn stage B1, 2026-10-20) each member's entry of the registries' map
        ([∗list] id ∈ ps, idWaitTokAt wn (idPfxOf (W16 (uint.Z id)), 0)) ∗
        -- (etcd-dist D7) each member's prefix's names, for its machine's `idPfxInv`
        [∗list] id ∈ ps, idPfxTok gen (idPfxOf (W16 (uint.Z id))) := by
  have HB := Hbc.boot
  have hcc := Hbc.cc
  have Hurl := Hbc.urls
  obtain ⟨Hpnd, Hok, Hlen⟩ := idPfxsOf_ok ps Hbc.lowNodup Hbc.lowNz
  have hboot := srvBootLogOk_of_BootLog ps ctxs boot HB
  obtain ⟨hidx, hty⟩ := bootEntries_ok ps _ hboot
  have hbne : boot ≠ [] := by
    intro h
    have := HB.1
    rw [h] at this
    exact Hne (List.length_eq_zero_iff.1 this.symm)
  have hnf : ∀ m ∈ bootEntries (LogEntry.toEntries boot 0),
      ¬ m.toLE.isFiller ∧ ¬ m.toLE.isEmptyV2 := by
    intro m hm
    refine ⟨fun hf => ?_, fun hf => ?_⟩
    · obtain ⟨-, h⟩ := hf
      simp only [EntryModel.toLE] at h
      rw [hty m hm] at h
      exact absurd h (by word)
    · obtain ⟨-, h⟩ := hf
      simp only [EntryModel.toLE] at h
      rw [hty m hm] at h
      exact absurd h (by word)
  have hnn : ∀ m ∈ bootEntries (LogEntry.toEntries boot 0), m.typ ≠ W32 0 := by
    intro m hm
    rw [hty m hm]
    decide
  have hccL : ∀ m ∈ bootEntries (LogEntry.toEntries boot 0), m.typ = W32 1 →
      ccBootOk (GMap.listToSet ps) m.data := by
    intro m hm _
    unfold bootEntries at hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
    exact (hcc e he).2
  have hcne : GMap.listToSet ps ≠ ∅ := by
    intro h
    obtain ⟨p, ps', rfl⟩ := List.exists_cons_of_ne_nil Hne
    have : p ∈ GMap.listToSet (p :: ps') :=
      (GMap.elem_of_list_to_set p _).2 (List.mem_cons_self ..)
    rw [h] at this
    exact (GMap.not_elem_of_empty p) this
  have hnz' : W64 0 ∉ GMap.listToSet ps := fun h => Hnz ((GMap.elem_of_list_to_set _ _).1 h)
  have hsz : GMap.size (GMap.listToSet ps) < 2 ^ 62 := by
    rw [GMap.size_list_to_set ps Hnd]; omega
  have hval := Membership.simple_valid _ hcne hnz' hsz
  imod (idCluster_alloc (GF := GF) (idPfxsOf ps) srvFloorFacts xs ⊤ Hpnd Hok)
    with ⟨%issued, %cnt, %wn, %fs, %gen, #Hcl, #H0, Hps, Htoks⟩
  -- (R2c) each member's first key: its list, its registry cell, its facts' parameter
  ihave ⟨Hps, Hrest⟩ := (BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).1 $$ Hps
  ihave ⟨Hwns, Hfs⟩ := (BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).1 $$ Hrest
  imod (snapDirs_alloc (GF := GF) ps Hnd) with ⟨%sl, Hsd⟩
  -- the node API's cluster from the bootstrap log, proposals not duplicated
  -- (raft-entsize §2) the cluster's bound on proposed data, `2^30`, met by the boot entries
  -- (`BootCore`'s `bootDataOk`)
  imod (cluster_alloc_bootG (GF := GF) srvClusterN ps ctxs boot false sl (some (2 ^ 30)) ⊤ ns
      (fun _ => hbne) Hrb Hne Hnd Hnz (by omega) HB (fun _ h => by cases h; omega)
      (fun _ h e he => by cases h; have := Hbc.data e he; unfold bootCtxMax at this; omega))
    with ⟨%cl, ⟨%Hdup, %Hcsl, %Hbl, %Hmd, %Hns⟩, %HtrC, Hops, Hctxs, #Hst, Hdec, #Hca0, Hsm, Hslots,
      #Hbl0c, Hboots⟩
  imod confPolicy_alloc cl srvConfN (srvRule (W64 0) (LogEntry.toEntries boot 0)) ⊤ $$ Hdec
    with #Hpol
  imod (inv_alloc srvSnapsN ⊤ (srvSnapsReg (GF := GF) cl)) $$ [Hsm] with #Hsinv
  · inext; iapply srvSnapsReg_nil; iexact Hsm
  -- the server's raft names over it, its log of requested entries at the bootstrap log
  imod (srvLogInv_alloc (GF := GF) cl ps (srvRule (W64 0) (LogEntry.toEntries boot 0))
      (LogEntry.toEntries boot 0) reg sl false (bootEntries (LogEntry.toEntries boot 0)) ⊤
      hidx hnf hnn hccL) $$ [Hops]
    with ⟨%γ, %Hγ, #Hli, HL, #Hlb0, Hfresh, Hrdf⟩
  · rw [bootEntries_toLE]; iexact Hops
  obtain ⟨hcl, hvs, hrule, hbt, hreg, hsl, hao⟩ := Hγ
  ihave #Hfits : iprop(readyFits (GF := GF) cl srvClusterN) $$ []
  · iapply readyFits_intro
    rw [Hbl]; exact Hrb2
  ihave #Hcok : srvClusterOk (⟨γ, [], W64 0⟩ : ServerRaftNames) $$ []
  · iunfold srvClusterOk
    simp only [hcl, hvs, hrule, SrvRaft.cfg]
    iframe Hst Hpol Hca0 Hfits Hsinv
    ipureintro
    exact ⟨Hdup, srvRule_keeps _ _ _ hval, by rw [Hcsl, hsl], by rw [Hbl, hbt]; simp [LogEntry.toEntries],
      by rw [hbt]; exact Hurl, HtrC, Hmd, fun e he => (hcc e (by rw [← hbt]; exact he)).2⟩
  ihave #Hsrl : srvRaftLogInv (⟨γ, [], W64 0⟩ : ServerRaftNames) $$ []
  · iunfold srvRaftLogInv
    iframe Hli Hcok Hlb0
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; rfl
    -- (2026-10-31, S5) the bootstrap log committed first
    isplitr
    · iunfold srvRLogLb
      isplitl
      · have he : srvLE (⟨γ, [], W64 0⟩ : ServerRaftNames) (γ.boot.map EntryModel.ofM) = boot := by
          simp only [srvLE, List.nil_append]; rw [hbt]; exact bootEntries_toLE boot
        rw [he]; simp only [hcl]; iexact Hbl0c
      · ipureintro; rw [hbt]; exact hidx
    ipureintro
    show γ.vs ≠ [] ∧ γ.vs.Nodup ∧ srvBootLogOk γ.vs γ.boot ∧ γ.vs.length < 2 ^ 16
    rw [hvs, hbt]; exact ⟨Hne, Hnd, hboot, by omega⟩
  -- the KV invariant at the bootstrap log
  let γk0 : KVNames := ⟨0, W64 0, apply.alarmChain false false false, [[], []], 0, 0,
    ⟨issued, cnt, 0, gp, wn, 0, fs, 0, gen⟩, 0, cmp, γ.log, cret, lm, gps⟩
  imod ghostVar_alloc (GF := GF) (kvModelSt γk0 (bootEntries γ.boot)) with ⟨%γst, Hstv⟩
  let γk : KVNames := { γk0 with st := γst }
  have hm : kvModelSt γk (bootEntries γ.boot) = kvModelSt γk0 (bootEntries γ.boot) := rfl
  imod (kvInv_alloc_boot (GF := GF) ⟨γ, [], W64 0⟩ γk ps ⊤ rfl rfl
      (by show srvBootLogOk ps γ.boot; rw [hbt]; exact hboot)
      (fun e he => by
        show ccIdOf e.Data' = W64 0 ∧ ccBootOk γ.cfg e.Data'
        unfold SrvRaft.cfg
        rw [hvs]
        exact hcc e (by rw [← hbt]; exact he))
      rfl rfl (by simp [γk, γk0])
      (by intro cs hcs c hc; simp only [γk, γk0, List.mem_cons, List.not_mem_nil, _root_.or_false] at hcs
          rcases hcs with rfl | rfl <;> simp at hc)
      (mvcc.LogPutsLe.empties _) rfl hao
      ⟨by simp [γk, γk0], by rw [hbt]; unfold LogEntry.toEntries; simp; omega⟩ hgps)
    $$ [HL] [Hstv] with ⟨#Hkv, Hetcd⟩
  · simp only [hbt]; iexact HL
  · rw [hm]; iexact Hstv
  -- the mints
  imod (srvPropMint_alloc ⟨γ, [], W64 0⟩ γk.ids ⊤) $$ Hfresh with #Hpm
  imod (srvRdCtxInv_alloc ⟨γ, [], W64 0⟩ issued ⊤) $$ Hrdf [Hctxs] with #Hrc
  · simp only [hcl]; iexact Hctxs
  imodintro
  iexists γ, issued, cnt, wn, fs, gen, γk
  iframe Hsrl Hkv Hetcd Hcl H0 Hpm Hrc
  isplitr
  · ipureintro
    exact ⟨hvs, hrule, hbt, hreg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  isplitr
  · ipureintro; rw [hcl]; exact Hns
  isplitl [Hps Hfs Hsd Hboots Hslots]
  · iapply (BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).2
    ihave Hbc : iprop([∗list] id ∈ ps, ((nodeBootG γ.cl srvClusterN ps ctxs id (LogEntry.toEntries boot 0) ∗
        raftState γ.cl id RaftState.init ∗ nodeVacant γ.cl id) ∗
        ∃ γd : GName, ⌜γ.snapLoc id = some γd⌝ ∗ ghostMapAuth (GF := GF) γd 1 (∅ : GMap w64 Unit)))
      $$ [Hsd Hboots Hslots]
    · iapply (BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).2
      rw [hcl, hsl]
      isplitl [Hboots Hslots]
      · iapply (BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).2
        iframe Hboots Hslots
      iexact Hsd
    have hm : ([∗list] p ∈ idPfxsOf ps, (p, 0) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry)) =
        ([∗list] id ∈ ps, ((idPfxOf (W16 (uint.Z id)), 0) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) : IProp GF)) := by
      unfold idPfxsOf; rw [BigSepL.bigSepL_map]
    rw [← hm]
    iframe Hps
    iapply (BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).2
    iframe Hbc
    have hf : ([∗list] p ∈ idPfxsOf ps, idKeyFactAt (GF := GF) fs (p, 0) (xs p)) =
        ([∗list] id ∈ ps, idKeyFactAt (GF := GF) fs (idPfxOf (W16 (uint.Z id)), 0)
          (xs (idPfxOf (W16 (uint.Z id))))) := by
      unfold idPfxsOf; rw [BigSepL.bigSepL_map]
    rw [← hf]
    iexact Hfs
  have hm : ([∗list] p ∈ idPfxsOf ps, idWaitTokAt (GF := GF) wn (p, 0)) =
      ([∗list] id ∈ ps, idWaitTokAt (GF := GF) wn (idPfxOf (W16 (uint.Z id)), 0)) := by
    unfold idPfxsOf; rw [BigSepL.bigSepL_map]
  rw [← hm]
  iframe Hwns
  have ht : ([∗list] p ∈ idPfxsOf ps, idPfxTok (GF := GF) gen p) =
      ([∗list] id ∈ ps, idPfxTok (GF := GF) gen (idPfxOf (W16 (uint.Z id)))) := by
    unfold idPfxsOf; rw [BigSepL.bigSepL_map]
  rw [← ht]
  iexact Htoks

end allocG2

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A new cluster's resources, for the servers** (D21e (A), stage M4; 2026-10-27: over raft's
node API; see the file header): a static cluster of the peers `ps` from the bootstrap log `boot`
(`cluster_alloc` with leader transfer off and no snapshot's data vouched for), the server's raft
names over it (`srvLogInv_alloc`, at the `MemoryStorage` registry `reg` and the members' snapshot
directories) with the server's raft invariant (`srvRaftLogInv`: the cluster's kind, its allocation
`readyFits`, started from the bootstrap log), the KV
invariant at the bootstrap log (`kvInv_alloc_boot`), the cluster's claims at the claimers' facts
`Φs` (the caller's: a member's at its prefix), with the reserved id `0`, the proposals' mint, the
read contexts, and each member's share: its prefix's entry of the claims (2026-10-30: no read credits), the
its boot token and its snapshot directory. The pure premises (D21e (A),
`nonissues/etcd-request-id-member-prefix.md`): the members' ids' 16 low bits are distinct and not
`0`; every bootstrap conf change of id `0`, one `applyConfChange` takes (`ccBootOk`). (The lease-grant
plan's 2.3, the user's (C):) in a cluster that grants leases (`lg`), the KV invariant takes the KV
state's ghost variable whole and no client's `etcdKV` is returned; at `lg = false` as before.
(2026-11-09, raft-entsize [r3a]/[r3a']: the boot premises as one `BootCore`, which adds the bound
on the boot entries, `bootDataOk`, from which (2026-11-10) the allocation passes `maxData = some 2^30`.) -/
theorem srvClusterBoot_alloc (ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry)
    (xs : w64 → GName) (reg : GName)
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61)
    (Hbc : BootCore ps ctxs boot) (Hnd : ps.Nodup) (Hne : ps ≠ []) (Hnz : W64 0 ∉ ps) (cmp : Bool) (cret : Nat := 0) (lm : lease.Mode := .none) (gp : w64 := 0)
    -- (lease-mono3 step 2, 2026-11-14) the cluster's grant prefixes `gps`, with the prefix `gp`
    -- among them and distinct after `LeaseGrant`'s mask in the revocable mode (`kvPfxOk`)
    (gps : List w64 := [gp])
    (hgps : lm = .revocable → gp ∈ gps ∧ (gps.map (· &&& leaseIdMask)).Nodup :=
      by first | exact fun h => nomatch h | exact fun _ => ⟨List.mem_singleton_self _, (by simp)⟩)
    -- (auth-lease S4, D-k) raft's no-snapshot mode, the caller's choice (`cluster_alloc_ns`'s)
    (ns : Bool := false) :
    ⊢ bootMarshal (GF := GF) ps ctxs (LogEntry.toEntries boot 0) ={⊤}=∗
      ∃ (γ : SrvRaft) (issued cnt wn fs gen : GName) (γk : KVNames),
        ⌜γ.vs = ps ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧ γ.boot = LogEntry.toEntries boot 0 ∧ γ.reg = reg ∧
          γk.c0 = W64 0 ∧ γk.ch0 = apply.alarmChain false false false ∧ γk.log0 = [[], []] ∧
          γk.ids.issued = issued ∧ γk.ids.cnt = cnt ∧ γk.ids.wn = wn ∧ γk.ids.fs = fs ∧ γk.ids.gen = gen ∧
          γk.cmp = cmp ∧ γk.cret = cret ∧ γk.lm = lm ∧ γk.ids.pfx = gp ∧ γk.gps = gps⌝ ∗
        -- (auth-lease S4, D-k) in raft's no-snapshot mode exactly when `ns` (`cluster_alloc_ns`'s;
        -- until then `¬ clusterNoSnap γ.cl`, the `ns = false` instance)
        ⌜clusterNoSnap γ.cl ↔ ns = true⌝ ∗
        srvRaftLogInv (⟨γ, [], W64 0⟩ : ServerRaftNames) ∗
        kvInv ⟨γ, [], W64 0⟩ γk ∗
        (if γk.lg then iprop(True) else etcdKV γk (kvModelSt γk (bootEntries γ.boot))) ∗
        idClusterInv issued cnt wn fs gen srvFloorFacts ∗ (W64 0) ↪[issued]□ (none : Option IdClaimV) ∗
        srvPropMint ⟨γ, [], W64 0⟩ γk.ids ∗ srvRdCtxInv ⟨γ, [], W64 0⟩ issued ∗
        ([∗list] id ∈ ps, ((idPfxOf (W16 (uint.Z id)), 0) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗
          idKeyFactAt fs (idPfxOf (W16 (uint.Z id)), 0) (xs (idPfxOf (W16 (uint.Z id)))) ∗
          -- (2026-11-01, durability layer 4) with its durable state at `RaftState.init` and its
          -- vacant id (`cluster_alloc`'s, `StartNode`'s premises); (one-spec M1, 2026-12-06) as raft's
          -- sealed start state `raft.nodeStartAt … (.boot ctxs)`
          raft.nodeStartAt γ.cl srvClusterN ps id (.boot ctxs) ∗
          -- (2026-10-26, D22 J2) and its snapshot directory, empty (`SrvRaft.snapLoc`); (one-spec M1)
          -- as snap's sealed `snap.dirFresh`
          snap.dirFresh (γ.snapLoc id))) ∗
        -- (linkv-txn stage B1, 2026-10-20) each member's entry of the registries' map
        ([∗list] id ∈ ps, idWaitTokAt wn (idPfxOf (W16 (uint.Z id)), 0)) ∗
        -- (etcd-dist D7) each member's prefix's facts' invariant (one process: here)
        [∗list] id ∈ ps, idPfxInv gen (idPfxOf (W16 (uint.Z id))) := by
  letI := srvAnyStor (GF := GF)
  iintro #Hmarsh
  imod (srvClusterBoot_allocG (GF := GF) ps ctxs boot xs reg Hrb Hrb2 Hbc Hnd Hne Hnz cmp cret lm gp gps
      hgps ns)
    with ⟨%γ, %issued, %cnt, %wn, %fs, %gen, %γk, %Hγ, %Hns, #Hsrl, #Hkv, Hetcd, #Hcl, #H0, #Hpm, #Hrc,
      Hms, Hwns, Htoks⟩
  imod (idPfxInvs_alloc (GF := GF) gen (fun id : w64 => idPfxOf (W16 (uint.Z id))) ⊤ ps) $$ Htoks
    with Hpis
  have hbt : γ.boot = LogEntry.toEntries boot 0 := Hγ.2.2.1
  imodintro
  iexists γ, issued, cnt, wn, fs, gen, γk
  iframe Hsrl Hkv Hetcd Hcl H0 Hpm Hrc Hwns Hpis
  isplitr
  · ipureintro; exact Hγ
  isplitr
  · ipureintro; exact Hns
  iapply BigSepL.bigSepL_impl $$ Hms
  imodintro
  iintro %k %id %_ ⟨Hp, Hkf, ⟨Hnb, Hrs⟩, Hsd⟩
  iframe Hp Hkf
  isplitl [Hnb Hrs]
  · iapply (raft.nodeStartAt_boot_iff γ.cl srvClusterN ps id ctxs).2
    iframe Hrs
    iapply (nodeBoot_of_G γ.cl srvClusterN ps ctxs id (LogEntry.toEntries boot 0))
    iframe Hnb Hmarsh
  · icases Hsd with ⟨%γd, %hd, Hd⟩
    iapply (snap.dirFresh_intro (γ.snapLoc id) γd hd)
    iexact Hd

/-- (one-spec M1, 2026-12-06) **A member's row of `srvClusterBoot_alloc`, unbundled** to today's pieces (raft's
`nodeBoot`, `raftState`, `nodeVacant`; the snapshot directory's name and empty map), for the users that still take
them (until M4). -/
theorem srvBootRow_unbundle (γ : SrvRaft) (cnt fs : GName) (ps : List w64) (ctxs : List (List w8)) (id : w64)
    (x : GName) :
    (idPfxOf (W16 (uint.Z id)), 0) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗
      idKeyFactAt (GF := GF) fs (idPfxOf (W16 (uint.Z id)), 0) x ∗
      raft.nodeStartAt γ.cl srvClusterN ps id (.boot ctxs) ∗ snap.dirFresh (γ.snapLoc id) ⊢
    (idPfxOf (W16 (uint.Z id)), 0) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗
      idKeyFactAt fs (idPfxOf (W16 (uint.Z id)), 0) x ∗
      (nodeBoot γ.cl srvClusterN ps ctxs id ∗ raftState γ.cl id RaftState.init ∗ nodeVacant γ.cl id) ∗
      ∃ γd : GName, ⌜γ.snapLoc id = some γd⌝ ∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit) := by
  letI := srvAnyStor (GF := GF)
  iintro ⟨Hp, Hkf, Hn, Hd⟩
  iframe Hp Hkf
  isplitl [Hn]
  · iapply (raft.nodeStartAt_boot_iff γ.cl srvClusterN ps id ctxs).1
    iexact Hn
  · iapply (snap.dirFresh_elim (γ.snapLoc id))
    iexact Hd

/-- **A member's names and share** (D21e (A), stage M4; see the file header): for the member
`id` of a cluster allocated by `srvClusterBoot_alloc` (its KV names `γk`, its claims' names), the
request names `ρ`: its read names at the cluster's KV names but for its own applied height and the
certificate map `cok` (the member's store's), its id names (the cluster's claims, its slots, its
prefix); with its read names' fresh rows (`srvReadNamesFreshNK`), the KV invariant at its names
(`kvInv_congr`) and its share of the claims as idutil's bundle `idutil.idMember` over the key `x` (the one-spec
plan's M1 decision 3: its users build `srvReqIds` with `srvReqIds_intro` where they form `E₀`), from the cluster's
rows at the cluster's names (`srvClusterBoot_alloc`'s) and its prefix's entry, at the incarnation `n`. -/
theorem srvMemberBoot_allocK (γ : SrvRaft) (cnt : GName) (γk : KVNames) (id : w64)
    (cok : GName) (x : GName) (n : Nat)
    -- (lease-mono3 step 2, 2026-11-14; until then `γk.ids.pfx = idPfxOf id`, one member's) in the
    -- revocable mode the member's prefix is one of the cluster's grant prefixes, and the cluster's
    -- names meet the grant prefixes' condition
    (hpfx : γk.lm = .revocable → idPfxOf (W16 (uint.Z id)) ∈ γk.gps) (hpo : kvPfxOk γk) :
    ⊢ kvInv (GF := GF) ⟨γ, [], W64 0⟩ γk -∗
      idClusterInv γk.ids.issued cnt γk.ids.wn γk.ids.fs γk.ids.gen srvFloorFacts -∗
      idPfxInv γk.ids.gen (idPfxOf (W16 (uint.Z id))) -∗
      idKeyFactAt γk.ids.fs (idPfxOf (W16 (uint.Z id)), n) x -∗
      idNoZero γk.ids -∗
      (idPfxOf (W16 (uint.Z id)), n) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) -∗
      idWaitTokAt γk.ids.wn (idPfxOf (W16 (uint.Z id)), n) ==∗
      ∃ ρ : ReqNames,
        ⌜ρ.rd.raft = ⟨γ, [], W64 0⟩ ∧ ρ.rd.kv.st = γk.st ∧ ρ.rd.kv.c0 = γk.c0 ∧
          ρ.rd.kv.ch0 = γk.ch0 ∧ ρ.rd.kv.log0 = γk.log0 ∧
          ρ.rd.kv.cok = cok ∧ ρ.ids.issued = γk.ids.issued ∧ ρ.ids.cnt = cnt ∧
          ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) ∧ ρ.rd.kv.cmp = γk.cmp ∧ ρ.rd.kv.rlog = γk.rlog ∧
          ρ.rd.kv.cret = γk.cret ∧ ρ.rd.kv.lm = γk.lm ∧ ρ.ids.wn = γk.ids.wn ∧ ρ.ids.fs = γk.ids.fs ∧ ρ.ids.inc = n ∧
          ρ.ids.gen = γk.ids.gen ∧
          -- (O1-B, 2026-11-25) the read names' KV names `kvCongr` to the cluster's: what `Serve_dist` takes
          kvCongr ρ.rd.kv γk⌝ ∗
        kvInv ⟨γ, [], W64 0⟩ ρ.rd.kv ∗ srvReadNamesFreshNK ρ.rd ∗
        idutil.idMember ρ.ids x (idPfxOf (W16 (uint.Z id))) srvFloorFacts := by
  unfold idNoZero
  iintro #Hkv #Hcl #Hpi #Hkf #H0 Hp Hwt
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Unit) with ⟨%γsl, Hsl⟩
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Unit) with ⟨%γpd, Hpend⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%cursor, Hcursor, -⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γa, Ha, -⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γc, Hc, -⟩
  imod ghostVar_alloc (GF := GF) ((null, ⟨γa, γa⟩) : Loc × NeedNames) with ⟨%γn, Hn⟩
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := mvcc.Log) with ⟨%γl, Hl⟩
  imod ghostVar_alloc (GF := GF) false with ⟨%γp, Hpd⟩
  imod ghostVar_alloc (GF := GF) γk.log0.length with ⟨%γhi, Hhi⟩
  imodintro
  iexists ⟨0, ⟨cursor, γa, γc, γn, γl, γp, ⟨γ, [], W64 0⟩,
    ⟨γk.st, γk.c0, γk.ch0, γk.log0, cok, γhi,
      ⟨γk.ids.issued, cnt, γsl, idPfxOf (W16 (uint.Z id)), γk.ids.wn, n, γk.ids.fs, γpd, γk.ids.gen⟩, γk.hist, γk.cmp, γk.rlog,
      γk.cret, γk.lm, γk.gps⟩⟩⟩
  isplitr
  · ipureintro
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        ⟨fun _ => hpo, fun _ h => ⟨hpfx h, (hpo h).2⟩⟩⟩⟩
  isplitr
  · dsimp only
    rw [kvInv_congr _ ⟨γk.st, γk.c0, γk.ch0, γk.log0, cok, γhi,
      ⟨γk.ids.issued, cnt, γsl, idPfxOf (W16 (uint.Z id)), γk.ids.wn, n, γk.ids.fs, γpd, γk.ids.gen⟩, γk.hist, γk.cmp, γk.rlog,
      γk.cret, γk.lm, γk.gps⟩ γk
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        ⟨fun _ => hpo, fun _ h => ⟨hpfx h, (hpo h).2⟩⟩⟩]
    iexact Hkv
  isplitl [Hcursor Ha Hc Hl Hpd Hhi Hn]
  · iunfold srvReadNamesFreshNK
    iframe Hcursor Ha Hc Hl Hpd Hhi
    iexists _
    iexact Hn
  iapply (idutil.idMember_intro (GF := GF)
    (⟨γk.ids.issued, cnt, γsl, idPfxOf (W16 (uint.Z id)), γk.ids.wn, n, γk.ids.fs, γpd, γk.ids.gen⟩ : IdNames)
    x (idPfxOf (W16 (uint.Z id))) srvFloorFacts rfl)
  isplitr
  · iexact Hcl
  isplitr
  · iexact Hpi
  isplitr
  · iexact Hkf
  isplitr
  · iunfold idNoZero
    iexact H0
  isplitl [Hp Hsl Hpend]
  · iunfold idShare
    iframe Hp Hsl Hpend
  iexact Hwt

/-- **A member's names and share at its prefix's first key** (`srvMemberBoot_allocK` at the incarnation `0`). -/
theorem srvMemberBoot_alloc (γ : SrvRaft) (cnt : GName) (γk : KVNames) (id : w64)
    (cok : GName) (x : GName)
    (hpfx : γk.lm = .revocable → idPfxOf (W16 (uint.Z id)) ∈ γk.gps) (hpo : kvPfxOk γk) :
    ⊢ kvInv (GF := GF) ⟨γ, [], W64 0⟩ γk -∗
      idClusterInv γk.ids.issued cnt γk.ids.wn γk.ids.fs γk.ids.gen srvFloorFacts -∗
      idPfxInv γk.ids.gen (idPfxOf (W16 (uint.Z id))) -∗
      idKeyFactAt γk.ids.fs (idPfxOf (W16 (uint.Z id)), 0) x -∗
      idNoZero γk.ids -∗
      (idPfxOf (W16 (uint.Z id)), 0) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) -∗
      idWaitTokAt γk.ids.wn (idPfxOf (W16 (uint.Z id)), 0) ==∗
      ∃ ρ : ReqNames,
        ⌜ρ.rd.raft = ⟨γ, [], W64 0⟩ ∧ ρ.rd.kv.st = γk.st ∧ ρ.rd.kv.c0 = γk.c0 ∧
          ρ.rd.kv.ch0 = γk.ch0 ∧ ρ.rd.kv.log0 = γk.log0 ∧
          ρ.rd.kv.cok = cok ∧ ρ.ids.issued = γk.ids.issued ∧ ρ.ids.cnt = cnt ∧
          ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) ∧ ρ.rd.kv.cmp = γk.cmp ∧ ρ.rd.kv.rlog = γk.rlog ∧
          ρ.rd.kv.cret = γk.cret ∧ ρ.rd.kv.lm = γk.lm ∧ ρ.ids.wn = γk.ids.wn ∧ ρ.ids.fs = γk.ids.fs ∧ ρ.ids.inc = 0 ∧
          ρ.ids.gen = γk.ids.gen ∧ kvCongr ρ.rd.kv γk⌝ ∗
        kvInv ⟨γ, [], W64 0⟩ ρ.rd.kv ∗ srvReadNamesFreshNK ρ.rd ∗
        idutil.idMember ρ.ids x (idPfxOf (W16 (uint.Z id))) srvFloorFacts :=
  srvMemberBoot_allocK γ cnt γk id cok x 0 hpfx hpo

end alloc

section allocG1
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The fresh names chosen before `NewServer`** (D13a) but raft's, the read names and (since
stage M4) the id generator's: the server's names of the store's state (fresh at the empty history,
`srvApi.newServerStoreFreshA`; R6, 2026-11-07, the `lean` merge: until then mvcc's index names,
`mvcc.idxFresh`), its certificate map and the revisions' map. -/
theorem newServerNames_alloc :
    ⊢ |==> ∃ (γs : srvApi.KVSNames) (cok rev : GName),
      srvApi.newServerStoreFreshA (GF := GF) γs ∗
      ghostMapAuth cok 1 (∅ : GMap w64 mvcc.Log) ∗ ghostMapAuth rev 1 (∅ : GMap w64 Unit) := by
  istart
  imod ghostVar_alloc (GF := GF) ((([[], []] : mvcc.Log), (none : Option (List mvcc.Change))))
    with ⟨%gst, Hst⟩
  imod ghostVar_alloc (GF := GF) (-1 : Int) with ⟨%gcr, Hcr⟩
  imod mono_list_own_alloc (GF := GF) ([[], []] : mvcc.Log) with ⟨%gsl, Hsl, -⟩
  imod mono_list_own_alloc (GF := GF) ([[], []] : mvcc.Log) with ⟨%gnl, Hnl, -⟩
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := mvcc.Log) with ⟨%cok, Hcok⟩
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Unit) with ⟨%rev, Hrev⟩
  imodintro
  iexists ⟨gst, gcr, gsl, gnl⟩, cok, rev
  iframe Hcok Hrev
  iunfold srvApi.newServerStoreFreshA
  iframe

end allocG1

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]


/-- The client's `etcdKV` reads only the state's variable. -/
theorem etcdKV_congr (γk γk' : KVNames) (h : γk.st = γk'.st) (σ : KVState) :
    etcdKV (GF := GF) γk σ = etcdKV γk' σ := by
  unfold etcdKV; rw [h]

/-- The proposals' mint reads only the claims' map. -/
theorem srvPropMint_congr (γs : ServerRaftNames) (γi γi' : IdNames) (h : γi.issued = γi'.issued) :
    srvPropMint (GF := GF) γs γi = srvPropMint γs γi' := by
  unfold srvPropMint idClaimAny; rw [h]

/-- A list whose image is without repeats is without repeats. -/
theorem nodup_of_map {α β : Type} (f : α → β) : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.2 ⟨fun ha => h.1 (List.mem_map_of_mem ha), nodup_of_map f h.2⟩

end alloc

section allocG1
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- (2026-10-26, D22 J2, R-loc) **The members' snapshot directories, allocated empty**, before
the server's raft names (which name them, `SrvRaft.snapLoc`; raft's `reSnapLoc` until 2026-10-27):
one ghost map `index ↦ ()` per member of `ps` (distinct), each member's authority (what
`NewServer`'s `snapDir_init` takes). -/
theorem snapDirs_alloc : ∀ (ps : List w64), ps.Nodup →
    ⊢ |==> ∃ sl : w64 → Option GName,
      [∗list] id ∈ ps, ∃ γd : GName, ⌜sl id = some γd⌝ ∗
        ghostMapAuth (GF := GF) γd 1 (∅ : GMap w64 Unit)
  | [], _ => by
    istart
    imodintro
    iexists (fun _ => none)
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
    itrivial
  | a :: ps, hnd => by
    have hna : a ∉ ps := (List.nodup_cons.1 hnd).1
    istart
    imod (snapDirs_alloc ps (List.nodup_cons.1 hnd).2) with ⟨%sl, Hs⟩
    imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Unit) with ⟨%γa, Ha⟩
    imodintro
    iexists (fun x => if x = a then some γa else sl x)
    iapply BigSepL.bigSepL_cons.2
    isplitl [Ha]
    · iexists γa
      iframe Ha
      ipureintro; simp
    iapply (BigSepL.bigSepL_mono (PROP := IProp GF) (fun {k x} hk => ?_)) $$ Hs
    have hx : x ≠ a := fun h => hna (h ▸ List.mem_of_getElem? hk)
    iintro ⟨%γd, %h, H⟩
    iexists γd
    iframe H
    ipureintro; simp [hx, h]

/- (2026-10-30, the repair) `readCredits_members` is gone with raft's read credits. -/

end allocG1

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The node API's bootstrap log, as the server's entries, is the node API's log. -/
theorem bootEntries_toLE (boot : List LogEntry) :
    (bootEntries (LogEntry.toEntries boot 0)).map EntryModel.toLE = boot := by
  apply List.ext_getElem?
  intro n
  unfold bootEntries LogEntry.toEntries
  simp only [List.map_map, List.getElem?_map, List.getElem?_mapIdx]
  cases boot[n]? <;> rfl

end alloc

section allocG2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- (etcd-dist D7, 2026-11-23) **`srvClusterBoot_alloc` over the global ghost state**: without
`proto.Marshal`'s contract, each member's `nodeBootG`, and each prefix's names (`idPfxTok`). **A new
cluster's resources, for the servers** (D21e (A), stage M4; 2026-10-27: over raft's
node API; see the file header): a static cluster of the peers `ps` from the bootstrap log `boot`
(`cluster_alloc` with leader transfer off and no snapshot's data vouched for), the server's raft
names over it (`srvLogInv_alloc`, at the `MemoryStorage` registry `reg` and the members' snapshot
directories) with the server's raft invariant (`srvRaftLogInv`: the cluster's kind, its allocation
`readyFits`, started from the bootstrap log), the KV
invariant at the bootstrap log (`kvInv_alloc_boot`), the cluster's claims at the claimers' facts
`Φs` (the caller's: a member's at its prefix), with the reserved id `0`, the proposals' mint, the
read contexts, and each member's share: its prefix's entry of the claims (2026-10-30: no read credits), the
its boot token and its snapshot directory. The pure premises (D21e (A),
`nonissues/etcd-request-id-member-prefix.md`): the members' ids' 16 low bits are distinct and not
`0`; every bootstrap conf change of id `0`, one `applyConfChange` takes (`ccBootOk`). (The lease-grant
plan's 2.3, the user's (C):) in a cluster that grants leases (`lg`), the KV invariant takes the KV
state's ghost variable whole and no client's `etcdKV` is returned; at `lg = false` as before.
(2026-11-09, raft-entsize [r3a]/[r3a']: the boot premises as one `BootCore`, which adds the bound
on the boot entries, `bootDataOk`, from which (2026-11-10) the allocation passes `maxData = some 2^30`.) -/
theorem srvClusterBoot_allocG (ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry)
    (xs : w64 → GName) (reg : GName)
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61)
    (Hbc : BootCore ps ctxs boot) (Hnd : ps.Nodup) (Hne : ps ≠ []) (Hnz : W64 0 ∉ ps) (cmp : Bool) (cret : Nat := 0) (lm : lease.Mode := .none) (gp : w64 := 0)
    -- (lease-mono3 step 2, 2026-11-14) the cluster's grant prefixes `gps`, with the prefix `gp`
    -- among them and distinct after `LeaseGrant`'s mask in the revocable mode (`kvPfxOk`)
    (gps : List w64 := [gp])
    (hgps : lm = .revocable → gp ∈ gps ∧ (gps.map (· &&& leaseIdMask)).Nodup :=
      by first | exact fun h => nomatch h | exact fun _ => ⟨List.mem_singleton_self _, (by simp)⟩)
    -- (auth-lease S4, D-k) raft's no-snapshot mode, the caller's choice (`cluster_alloc_ns`'s)
    (ns : Bool := false) :
    ⊢ |={⊤}=> ∃ (γ : SrvRaft) (issued cnt wn fs gen : GName) (γk : KVNames),
        ⌜γ.vs = ps ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧ γ.boot = LogEntry.toEntries boot 0 ∧ γ.reg = reg ∧
          γk.c0 = W64 0 ∧ γk.ch0 = apply.alarmChain false false false ∧ γk.log0 = [[], []] ∧
          γk.ids.issued = issued ∧ γk.ids.cnt = cnt ∧ γk.ids.wn = wn ∧ γk.ids.fs = fs ∧ γk.ids.gen = gen ∧
          γk.cmp = cmp ∧ γk.cret = cret ∧ γk.lm = lm ∧ γk.ids.pfx = gp ∧ γk.gps = gps⌝ ∗
        -- (auth-lease S4, D-k) in raft's no-snapshot mode exactly when `ns` (`cluster_alloc_ns`'s;
        -- until then `¬ clusterNoSnap γ.cl`, the `ns = false` instance)
        ⌜clusterNoSnap γ.cl ↔ ns = true⌝ ∗
        srvRaftLogInv (⟨γ, [], W64 0⟩ : ServerRaftNames) ∗
        kvInv ⟨γ, [], W64 0⟩ γk ∗
        (if γk.lg then iprop(True) else etcdKV γk (kvModelSt γk (bootEntries γ.boot))) ∗
        idClusterInv issued cnt wn fs gen srvFloorFacts ∗ (W64 0) ↪[issued]□ (none : Option IdClaimV) ∗
        srvPropMint ⟨γ, [], W64 0⟩ γk.ids ∗ srvRdCtxInv ⟨γ, [], W64 0⟩ issued ∗
        ([∗list] id ∈ ps, ((idPfxOf (W16 (uint.Z id)), 0) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗
          idKeyFactAt fs (idPfxOf (W16 (uint.Z id)), 0) (xs (idPfxOf (W16 (uint.Z id)))) ∗
          -- (2026-11-01, durability layer 4) with its durable state at `RaftState.init` and its
          -- vacant id (`cluster_alloc`'s, `StartNode`'s premises)
          (nodeBootG γ.cl srvClusterN ps ctxs id (LogEntry.toEntries boot 0) ∗
            raftState γ.cl id RaftState.init ∗ nodeVacant γ.cl id) ∗
          -- (2026-10-26, D22 J2) and its snapshot directory, empty (`SrvRaft.snapLoc`)
          ∃ γd : GName, ⌜γ.snapLoc id = some γd⌝ ∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit))) ∗
        -- (linkv-txn stage B1, 2026-10-20) each member's entry of the registries' map
        ([∗list] id ∈ ps, idWaitTokAt wn (idPfxOf (W16 (uint.Z id)), 0)) ∗
        -- (etcd-dist D7) each member's prefix's names, for its machine's `idPfxInv`
        [∗list] id ∈ ps, idPfxTok gen (idPfxOf (W16 (uint.Z id))) := by
  have HB := Hbc.boot
  have hcc := Hbc.cc
  have Hurl := Hbc.urls
  obtain ⟨Hpnd, Hok, Hlen⟩ := idPfxsOf_ok ps Hbc.lowNodup Hbc.lowNz
  have hboot := srvBootLogOk_of_BootLog ps ctxs boot HB
  obtain ⟨hidx, hty⟩ := bootEntries_ok ps _ hboot
  have hbne : boot ≠ [] := by
    intro h
    have := HB.1
    rw [h] at this
    exact Hne (List.length_eq_zero_iff.1 this.symm)
  have hnf : ∀ m ∈ bootEntries (LogEntry.toEntries boot 0),
      ¬ m.toLE.isFiller ∧ ¬ m.toLE.isEmptyV2 := by
    intro m hm
    refine ⟨fun hf => ?_, fun hf => ?_⟩
    · obtain ⟨-, h⟩ := hf
      simp only [EntryModel.toLE] at h
      rw [hty m hm] at h
      exact absurd h (by word)
    · obtain ⟨-, h⟩ := hf
      simp only [EntryModel.toLE] at h
      rw [hty m hm] at h
      exact absurd h (by word)
  have hnn : ∀ m ∈ bootEntries (LogEntry.toEntries boot 0), m.typ ≠ W32 0 := by
    intro m hm
    rw [hty m hm]
    decide
  have hccL : ∀ m ∈ bootEntries (LogEntry.toEntries boot 0), m.typ = W32 1 →
      ccBootOk (GMap.listToSet ps) m.data := by
    intro m hm _
    unfold bootEntries at hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
    exact (hcc e he).2
  have hcne : GMap.listToSet ps ≠ ∅ := by
    intro h
    obtain ⟨p, ps', rfl⟩ := List.exists_cons_of_ne_nil Hne
    have : p ∈ GMap.listToSet (p :: ps') :=
      (GMap.elem_of_list_to_set p _).2 (List.mem_cons_self ..)
    rw [h] at this
    exact (GMap.not_elem_of_empty p) this
  have hnz' : W64 0 ∉ GMap.listToSet ps := fun h => Hnz ((GMap.elem_of_list_to_set _ _).1 h)
  have hsz : GMap.size (GMap.listToSet ps) < 2 ^ 62 := by
    rw [GMap.size_list_to_set ps Hnd]; omega
  have hval := Membership.simple_valid _ hcne hnz' hsz
  imod (idCluster_alloc (GF := GF) (idPfxsOf ps) srvFloorFacts xs ⊤ Hpnd Hok)
    with ⟨%issued, %cnt, %wn, %fs, %gen, #Hcl, #H0, Hps, Htoks⟩
  -- (R2c) each member's first key: its list, its registry cell, its facts' parameter
  ihave ⟨Hps, Hrest⟩ := (BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).1 $$ Hps
  ihave ⟨Hwns, Hfs⟩ := (BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).1 $$ Hrest
  imod (snapDirs_alloc (GF := GF) ps Hnd) with ⟨%sl, Hsd⟩
  -- the node API's cluster from the bootstrap log, proposals not duplicated
  -- (raft-entsize §2) the cluster's bound on proposed data, `2^30`, met by the boot entries
  -- (`BootCore`'s `bootDataOk`)
  imod (cluster_alloc_bootG (GF := GF) srvClusterN ps ctxs boot false sl (some (2 ^ 30)) ⊤ ns
      (fun _ => hbne) Hrb Hne Hnd Hnz (by omega) HB (fun _ h => by cases h; omega)
      (fun _ h e he => by cases h; have := Hbc.data e he; unfold bootCtxMax at this; omega))
    with ⟨%cl, ⟨%Hdup, %Hcsl, %Hbl, %Hmd, %Hns⟩, %HtrC, Hops, Hctxs, #Hst, Hdec, #Hca0, Hsm, Hslots,
      #Hbl0c, Hboots⟩
  imod confPolicy_alloc cl srvConfN (srvRule (W64 0) (LogEntry.toEntries boot 0)) ⊤ $$ Hdec
    with #Hpol
  imod (inv_alloc srvSnapsN ⊤ (srvSnapsReg (GF := GF) cl)) $$ [Hsm] with #Hsinv
  · inext; iapply srvSnapsReg_nil; iexact Hsm
  -- the server's raft names over it, its log of requested entries at the bootstrap log
  imod (srvLogInv_alloc (GF := GF) cl ps (srvRule (W64 0) (LogEntry.toEntries boot 0))
      (LogEntry.toEntries boot 0) reg sl false (bootEntries (LogEntry.toEntries boot 0)) ⊤
      hidx hnf hnn hccL) $$ [Hops]
    with ⟨%γ, %Hγ, #Hli, HL, #Hlb0, Hfresh, Hrdf⟩
  · rw [bootEntries_toLE]; iexact Hops
  obtain ⟨hcl, hvs, hrule, hbt, hreg, hsl, hao⟩ := Hγ
  ihave #Hfits : iprop(readyFits (GF := GF) cl srvClusterN) $$ []
  · iapply readyFits_intro
    rw [Hbl]; exact Hrb2
  ihave #Hcok : srvClusterOk (⟨γ, [], W64 0⟩ : ServerRaftNames) $$ []
  · iunfold srvClusterOk
    simp only [hcl, hvs, hrule, SrvRaft.cfg]
    iframe Hst Hpol Hca0 Hfits Hsinv
    ipureintro
    exact ⟨Hdup, srvRule_keeps _ _ _ hval, by rw [Hcsl, hsl], by rw [Hbl, hbt]; simp [LogEntry.toEntries],
      by rw [hbt]; exact Hurl, HtrC, Hmd, fun e he => (hcc e (by rw [← hbt]; exact he)).2⟩
  ihave #Hsrl : srvRaftLogInv (⟨γ, [], W64 0⟩ : ServerRaftNames) $$ []
  · iunfold srvRaftLogInv
    iframe Hli Hcok Hlb0
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; rfl
    -- (2026-10-31, S5) the bootstrap log committed first
    isplitr
    · iunfold srvRLogLb
      isplitl
      · have he : srvLE (⟨γ, [], W64 0⟩ : ServerRaftNames) (γ.boot.map EntryModel.ofM) = boot := by
          simp only [srvLE, List.nil_append]; rw [hbt]; exact bootEntries_toLE boot
        rw [he]; simp only [hcl]; iexact Hbl0c
      · ipureintro; rw [hbt]; exact hidx
    ipureintro
    show γ.vs ≠ [] ∧ γ.vs.Nodup ∧ srvBootLogOk γ.vs γ.boot ∧ γ.vs.length < 2 ^ 16
    rw [hvs, hbt]; exact ⟨Hne, Hnd, hboot, by omega⟩
  -- the KV invariant at the bootstrap log
  let γk0 : KVNames := ⟨0, W64 0, apply.alarmChain false false false, [[], []], 0, 0,
    ⟨issued, cnt, 0, gp, wn, 0, fs, 0, gen⟩, 0, cmp, γ.log, cret, lm, gps⟩
  imod ghostVar_alloc (GF := GF) (kvModelSt γk0 (bootEntries γ.boot)) with ⟨%γst, Hstv⟩
  let γk : KVNames := { γk0 with st := γst }
  have hm : kvModelSt γk (bootEntries γ.boot) = kvModelSt γk0 (bootEntries γ.boot) := rfl
  imod (kvInv_alloc_boot (GF := GF) ⟨γ, [], W64 0⟩ γk ps ⊤ rfl rfl
      (by show srvBootLogOk ps γ.boot; rw [hbt]; exact hboot)
      (fun e he => by
        show ccIdOf e.Data' = W64 0 ∧ ccBootOk γ.cfg e.Data'
        unfold SrvRaft.cfg
        rw [hvs]
        exact hcc e (by rw [← hbt]; exact he))
      rfl rfl (by simp [γk, γk0])
      (by intro cs hcs c hc; simp only [γk, γk0, List.mem_cons, List.not_mem_nil, _root_.or_false] at hcs
          rcases hcs with rfl | rfl <;> simp at hc)
      (mvcc.LogPutsLe.empties _) rfl hao
      ⟨by simp [γk, γk0], by rw [hbt]; unfold LogEntry.toEntries; simp; omega⟩ hgps)
    $$ [HL] [Hstv] with ⟨#Hkv, Hetcd⟩
  · simp only [hbt]; iexact HL
  · rw [hm]; iexact Hstv
  -- the mints
  imod (srvPropMint_alloc ⟨γ, [], W64 0⟩ γk.ids ⊤) $$ Hfresh with #Hpm
  imod (srvRdCtxInv_alloc ⟨γ, [], W64 0⟩ issued ⊤) $$ Hrdf [Hctxs] with #Hrc
  · simp only [hcl]; iexact Hctxs
  imodintro
  iexists γ, issued, cnt, wn, fs, gen, γk
  iframe Hsrl Hkv Hetcd Hcl H0 Hpm Hrc
  isplitr
  · ipureintro
    exact ⟨hvs, hrule, hbt, hreg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  isplitr
  · ipureintro; rw [hcl]; exact Hns
  isplitl [Hps Hfs Hsd Hboots Hslots]
  · iapply (BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).2
    ihave Hbc : iprop([∗list] id ∈ ps, ((nodeBootG γ.cl srvClusterN ps ctxs id (LogEntry.toEntries boot 0) ∗
        raftState γ.cl id RaftState.init ∗ nodeVacant γ.cl id) ∗
        ∃ γd : GName, ⌜γ.snapLoc id = some γd⌝ ∗ ghostMapAuth (GF := GF) γd 1 (∅ : GMap w64 Unit)))
      $$ [Hsd Hboots Hslots]
    · iapply (BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).2
      rw [hcl, hsl]
      isplitl [Hboots Hslots]
      · iapply (BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).2
        iframe Hboots Hslots
      iexact Hsd
    have hm : ([∗list] p ∈ idPfxsOf ps, (p, 0) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry)) =
        ([∗list] id ∈ ps, ((idPfxOf (W16 (uint.Z id)), 0) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) : IProp GF)) := by
      unfold idPfxsOf; rw [BigSepL.bigSepL_map]
    rw [← hm]
    iframe Hps
    iapply (BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).2
    iframe Hbc
    have hf : ([∗list] p ∈ idPfxsOf ps, idKeyFactAt (GF := GF) fs (p, 0) (xs p)) =
        ([∗list] id ∈ ps, idKeyFactAt (GF := GF) fs (idPfxOf (W16 (uint.Z id)), 0)
          (xs (idPfxOf (W16 (uint.Z id))))) := by
      unfold idPfxsOf; rw [BigSepL.bigSepL_map]
    rw [← hf]
    iexact Hfs
  have hm : ([∗list] p ∈ idPfxsOf ps, idWaitTokAt (GF := GF) wn (p, 0)) =
      ([∗list] id ∈ ps, idWaitTokAt (GF := GF) wn (idPfxOf (W16 (uint.Z id)), 0)) := by
    unfold idPfxsOf; rw [BigSepL.bigSepL_map]
  rw [← hm]
  iframe Hwns
  have ht : ([∗list] p ∈ idPfxsOf ps, idPfxTok (GF := GF) gen p) =
      ([∗list] id ∈ ps, idPfxTok (GF := GF) gen (idPfxOf (W16 (uint.Z id)))) := by
    unfold idPfxsOf; rw [BigSepL.bigSepL_map]
  rw [← ht]
  iexact Htoks

end allocG2

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A new cluster's resources, for the servers** (D21e (A), stage M4; 2026-10-27: over raft's
node API; see the file header): a static cluster of the peers `ps` from the bootstrap log `boot`
(`cluster_alloc` with leader transfer off and no snapshot's data vouched for), the server's raft
names over it (`srvLogInv_alloc`, at the `MemoryStorage` registry `reg` and the members' snapshot
directories) with the server's raft invariant (`srvRaftLogInv`: the cluster's kind, its allocation
`readyFits`, started from the bootstrap log), the KV
invariant at the bootstrap log (`kvInv_alloc_boot`), the cluster's claims at the claimers' facts
`Φs` (the caller's: a member's at its prefix), with the reserved id `0`, the proposals' mint, the
read contexts, and each member's share: its prefix's entry of the claims (2026-10-30: no read credits), the
its boot token and its snapshot directory. The pure premises (D21e (A),
`nonissues/etcd-request-id-member-prefix.md`): the members' ids' 16 low bits are distinct and not
`0`; every bootstrap conf change of id `0`, one `applyConfChange` takes (`ccBootOk`). (The lease-grant
plan's 2.3, the user's (C):) in a cluster that grants leases (`lg`), the KV invariant takes the KV
state's ghost variable whole and no client's `etcdKV` is returned; at `lg = false` as before.
(2026-11-09, raft-entsize [r3a]/[r3a']: the boot premises as one `BootCore`, which adds the bound
on the boot entries, `bootDataOk`, from which (2026-11-10) the allocation passes `maxData = some 2^30`.) -/
theorem srvClusterBoot_alloc (ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry)
    (xs : w64 → GName) (reg : GName)
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61)
    (Hbc : BootCore ps ctxs boot) (Hnd : ps.Nodup) (Hne : ps ≠ []) (Hnz : W64 0 ∉ ps) (cmp : Bool) (cret : Nat := 0) (lm : lease.Mode := .none) (gp : w64 := 0)
    -- (lease-mono3 step 2, 2026-11-14) the cluster's grant prefixes `gps`, with the prefix `gp`
    -- among them and distinct after `LeaseGrant`'s mask in the revocable mode (`kvPfxOk`)
    (gps : List w64 := [gp])
    (hgps : lm = .revocable → gp ∈ gps ∧ (gps.map (· &&& leaseIdMask)).Nodup :=
      by first | exact fun h => nomatch h | exact fun _ => ⟨List.mem_singleton_self _, (by simp)⟩)
    -- (auth-lease S4, D-k) raft's no-snapshot mode, the caller's choice (`cluster_alloc_ns`'s)
    (ns : Bool := false) :
    ⊢ bootMarshal (GF := GF) ps ctxs (LogEntry.toEntries boot 0) ={⊤}=∗
      ∃ (γ : SrvRaft) (issued cnt wn fs gen : GName) (γk : KVNames),
        ⌜γ.vs = ps ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧ γ.boot = LogEntry.toEntries boot 0 ∧ γ.reg = reg ∧
          γk.c0 = W64 0 ∧ γk.ch0 = apply.alarmChain false false false ∧ γk.log0 = [[], []] ∧
          γk.ids.issued = issued ∧ γk.ids.cnt = cnt ∧ γk.ids.wn = wn ∧ γk.ids.fs = fs ∧ γk.ids.gen = gen ∧
          γk.cmp = cmp ∧ γk.cret = cret ∧ γk.lm = lm ∧ γk.ids.pfx = gp ∧ γk.gps = gps⌝ ∗
        -- (auth-lease S4, D-k) in raft's no-snapshot mode exactly when `ns` (`cluster_alloc_ns`'s;
        -- until then `¬ clusterNoSnap γ.cl`, the `ns = false` instance)
        ⌜clusterNoSnap γ.cl ↔ ns = true⌝ ∗
        srvRaftLogInv (⟨γ, [], W64 0⟩ : ServerRaftNames) ∗
        kvInv ⟨γ, [], W64 0⟩ γk ∗
        (if γk.lg then iprop(True) else etcdKV γk (kvModelSt γk (bootEntries γ.boot))) ∗
        idClusterInv issued cnt wn fs gen srvFloorFacts ∗ (W64 0) ↪[issued]□ (none : Option IdClaimV) ∗
        srvPropMint ⟨γ, [], W64 0⟩ γk.ids ∗ srvRdCtxInv ⟨γ, [], W64 0⟩ issued ∗
        ([∗list] id ∈ ps, ((idPfxOf (W16 (uint.Z id)), 0) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗
          idKeyFactAt fs (idPfxOf (W16 (uint.Z id)), 0) (xs (idPfxOf (W16 (uint.Z id)))) ∗
          -- (2026-11-01, durability layer 4) with its durable state at `RaftState.init` and its
          -- vacant id (`cluster_alloc`'s, `StartNode`'s premises); (one-spec M1, 2026-12-06) as raft's
          -- sealed start state `raft.nodeStartAt … (.boot ctxs)`
          raft.nodeStartAt γ.cl srvClusterN ps id (.boot ctxs) ∗
          -- (2026-10-26, D22 J2) and its snapshot directory, empty (`SrvRaft.snapLoc`); (one-spec M1)
          -- as snap's sealed `snap.dirFresh`
          snap.dirFresh (γ.snapLoc id))) ∗
        -- (linkv-txn stage B1, 2026-10-20) each member's entry of the registries' map
        ([∗list] id ∈ ps, idWaitTokAt wn (idPfxOf (W16 (uint.Z id)), 0)) ∗
        -- (etcd-dist D7) each member's prefix's facts' invariant (one process: here)
        [∗list] id ∈ ps, idPfxInv gen (idPfxOf (W16 (uint.Z id))) := by
  letI := srvAnyStor (GF := GF)
  iintro #Hmarsh
  imod (srvClusterBoot_allocG (GF := GF) ps ctxs boot xs reg Hrb Hrb2 Hbc Hnd Hne Hnz cmp cret lm gp gps
      hgps ns)
    with ⟨%γ, %issued, %cnt, %wn, %fs, %gen, %γk, %Hγ, %Hns, #Hsrl, #Hkv, Hetcd, #Hcl, #H0, #Hpm, #Hrc,
      Hms, Hwns, Htoks⟩
  imod (idPfxInvs_alloc (GF := GF) gen (fun id : w64 => idPfxOf (W16 (uint.Z id))) ⊤ ps) $$ Htoks
    with Hpis
  have hbt : γ.boot = LogEntry.toEntries boot 0 := Hγ.2.2.1
  imodintro
  iexists γ, issued, cnt, wn, fs, gen, γk
  iframe Hsrl Hkv Hetcd Hcl H0 Hpm Hrc Hwns Hpis
  isplitr
  · ipureintro; exact Hγ
  isplitr
  · ipureintro; exact Hns
  iapply BigSepL.bigSepL_impl $$ Hms
  imodintro
  iintro %k %id %_ ⟨Hp, Hkf, ⟨Hnb, Hrs⟩, Hsd⟩
  iframe Hp Hkf
  isplitl [Hnb Hrs]
  · iapply (raft.nodeStartAt_boot_iff γ.cl srvClusterN ps id ctxs).2
    iframe Hrs
    iapply (nodeBoot_of_G γ.cl srvClusterN ps ctxs id (LogEntry.toEntries boot 0))
    iframe Hnb Hmarsh
  · icases Hsd with ⟨%γd, %hd, Hd⟩
    iapply (snap.dirFresh_intro (γ.snapLoc id) γd hd)
    iexact Hd

/-- (one-spec M1, 2026-12-06) **A member's row of `srvClusterBoot_alloc`, unbundled** to today's pieces (raft's
`nodeBoot`, `raftState`, `nodeVacant`; the snapshot directory's name and empty map), for the users that still take
them (until M4). -/
theorem srvBootRow_unbundle (γ : SrvRaft) (cnt fs : GName) (ps : List w64) (ctxs : List (List w8)) (id : w64)
    (x : GName) :
    (idPfxOf (W16 (uint.Z id)), 0) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗
      idKeyFactAt (GF := GF) fs (idPfxOf (W16 (uint.Z id)), 0) x ∗
      raft.nodeStartAt γ.cl srvClusterN ps id (.boot ctxs) ∗ snap.dirFresh (γ.snapLoc id) ⊢
    (idPfxOf (W16 (uint.Z id)), 0) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗
      idKeyFactAt fs (idPfxOf (W16 (uint.Z id)), 0) x ∗
      (nodeBoot γ.cl srvClusterN ps ctxs id ∗ raftState γ.cl id RaftState.init ∗ nodeVacant γ.cl id) ∗
      ∃ γd : GName, ⌜γ.snapLoc id = some γd⌝ ∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit) := by
  letI := srvAnyStor (GF := GF)
  iintro ⟨Hp, Hkf, Hn, Hd⟩
  iframe Hp Hkf
  isplitl [Hn]
  · iapply (raft.nodeStartAt_boot_iff γ.cl srvClusterN ps id ctxs).1
    iexact Hn
  · iapply (snap.dirFresh_elim (γ.snapLoc id))
    iexact Hd

/-- **A member's names and share** (D21e (A), stage M4; see the file header): for the member
`id` of a cluster allocated by `srvClusterBoot_alloc` (its KV names `γk`, its claims' names), the
request names `ρ`: its read names at the cluster's KV names but for its own applied height and the
certificate map `cok` (the member's store's), its id names (the cluster's claims, its slots, its
prefix); with its read names' fresh rows (`srvReadNamesFreshNK`), the KV invariant at its names
(`kvInv_congr`) and its share of the claims as idutil's bundle `idutil.idMember` over the key `x` (the one-spec
plan's M1 decision 3: its users build `srvReqIds` with `srvReqIds_intro` where they form `E₀`), from the cluster's
rows at the cluster's names (`srvClusterBoot_alloc`'s) and its prefix's entry, at the incarnation `n`. -/
theorem srvMemberBoot_allocK (γ : SrvRaft) (cnt : GName) (γk : KVNames) (id : w64)
    (cok : GName) (x : GName) (n : Nat)
    -- (lease-mono3 step 2, 2026-11-14; until then `γk.ids.pfx = idPfxOf id`, one member's) in the
    -- revocable mode the member's prefix is one of the cluster's grant prefixes, and the cluster's
    -- names meet the grant prefixes' condition
    (hpfx : γk.lm = .revocable → idPfxOf (W16 (uint.Z id)) ∈ γk.gps) (hpo : kvPfxOk γk) :
    ⊢ kvInv (GF := GF) ⟨γ, [], W64 0⟩ γk -∗
      idClusterInv γk.ids.issued cnt γk.ids.wn γk.ids.fs γk.ids.gen srvFloorFacts -∗
      idPfxInv γk.ids.gen (idPfxOf (W16 (uint.Z id))) -∗
      idKeyFactAt γk.ids.fs (idPfxOf (W16 (uint.Z id)), n) x -∗
      idNoZero γk.ids -∗
      (idPfxOf (W16 (uint.Z id)), n) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) -∗
      idWaitTokAt γk.ids.wn (idPfxOf (W16 (uint.Z id)), n) ==∗
      ∃ ρ : ReqNames,
        ⌜ρ.rd.raft = ⟨γ, [], W64 0⟩ ∧ ρ.rd.kv.st = γk.st ∧ ρ.rd.kv.c0 = γk.c0 ∧
          ρ.rd.kv.ch0 = γk.ch0 ∧ ρ.rd.kv.log0 = γk.log0 ∧
          ρ.rd.kv.cok = cok ∧ ρ.ids.issued = γk.ids.issued ∧ ρ.ids.cnt = cnt ∧
          ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) ∧ ρ.rd.kv.cmp = γk.cmp ∧ ρ.rd.kv.rlog = γk.rlog ∧
          ρ.rd.kv.cret = γk.cret ∧ ρ.rd.kv.lm = γk.lm ∧ ρ.ids.wn = γk.ids.wn ∧ ρ.ids.fs = γk.ids.fs ∧ ρ.ids.inc = n ∧
          ρ.ids.gen = γk.ids.gen ∧
          -- (O1-B, 2026-11-25) the read names' KV names `kvCongr` to the cluster's: what `Serve_dist` takes
          kvCongr ρ.rd.kv γk⌝ ∗
        kvInv ⟨γ, [], W64 0⟩ ρ.rd.kv ∗ srvReadNamesFreshNK ρ.rd ∗
        idutil.idMember ρ.ids x (idPfxOf (W16 (uint.Z id))) srvFloorFacts := by
  unfold idNoZero
  iintro #Hkv #Hcl #Hpi #Hkf #H0 Hp Hwt
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Unit) with ⟨%γsl, Hsl⟩
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Unit) with ⟨%γpd, Hpend⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%cursor, Hcursor, -⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γa, Ha, -⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γc, Hc, -⟩
  imod ghostVar_alloc (GF := GF) ((null, ⟨γa, γa⟩) : Loc × NeedNames) with ⟨%γn, Hn⟩
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := mvcc.Log) with ⟨%γl, Hl⟩
  imod ghostVar_alloc (GF := GF) false with ⟨%γp, Hpd⟩
  imod ghostVar_alloc (GF := GF) γk.log0.length with ⟨%γhi, Hhi⟩
  imodintro
  iexists ⟨0, ⟨cursor, γa, γc, γn, γl, γp, ⟨γ, [], W64 0⟩,
    ⟨γk.st, γk.c0, γk.ch0, γk.log0, cok, γhi,
      ⟨γk.ids.issued, cnt, γsl, idPfxOf (W16 (uint.Z id)), γk.ids.wn, n, γk.ids.fs, γpd, γk.ids.gen⟩, γk.hist, γk.cmp, γk.rlog,
      γk.cret, γk.lm, γk.gps⟩⟩⟩
  isplitr
  · ipureintro
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        ⟨fun _ => hpo, fun _ h => ⟨hpfx h, (hpo h).2⟩⟩⟩⟩
  isplitr
  · dsimp only
    rw [kvInv_congr _ ⟨γk.st, γk.c0, γk.ch0, γk.log0, cok, γhi,
      ⟨γk.ids.issued, cnt, γsl, idPfxOf (W16 (uint.Z id)), γk.ids.wn, n, γk.ids.fs, γpd, γk.ids.gen⟩, γk.hist, γk.cmp, γk.rlog,
      γk.cret, γk.lm, γk.gps⟩ γk
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        ⟨fun _ => hpo, fun _ h => ⟨hpfx h, (hpo h).2⟩⟩⟩]
    iexact Hkv
  isplitl [Hcursor Ha Hc Hl Hpd Hhi Hn]
  · iunfold srvReadNamesFreshNK
    iframe Hcursor Ha Hc Hl Hpd Hhi
    iexists _
    iexact Hn
  iapply (idutil.idMember_intro (GF := GF)
    (⟨γk.ids.issued, cnt, γsl, idPfxOf (W16 (uint.Z id)), γk.ids.wn, n, γk.ids.fs, γpd, γk.ids.gen⟩ : IdNames)
    x (idPfxOf (W16 (uint.Z id))) srvFloorFacts rfl)
  isplitr
  · iexact Hcl
  isplitr
  · iexact Hpi
  isplitr
  · iexact Hkf
  isplitr
  · iunfold idNoZero
    iexact H0
  isplitl [Hp Hsl Hpend]
  · iunfold idShare
    iframe Hp Hsl Hpend
  iexact Hwt

/-- **A member's names and share at its prefix's first key** (`srvMemberBoot_allocK` at the incarnation `0`). -/
theorem srvMemberBoot_alloc (γ : SrvRaft) (cnt : GName) (γk : KVNames) (id : w64)
    (cok : GName)
    (hpfx : γk.lm = .revocable → idPfxOf (W16 (uint.Z id)) ∈ γk.gps) (hpo : kvPfxOk γk) :
    ⊢ kvInv (GF := GF) ⟨γ, [], W64 0⟩ γk -∗
      (idPfxOf (W16 (uint.Z id)), 0) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) -∗
      idWaitTokAt γk.ids.wn (idPfxOf (W16 (uint.Z id)), 0) ==∗
      ∃ ρ : ReqNames,
        ⌜ρ.rd.raft = ⟨γ, [], W64 0⟩ ∧ ρ.rd.kv.st = γk.st ∧ ρ.rd.kv.c0 = γk.c0 ∧
          ρ.rd.kv.ch0 = γk.ch0 ∧ ρ.rd.kv.log0 = γk.log0 ∧
          ρ.rd.kv.cok = cok ∧ ρ.ids.issued = γk.ids.issued ∧ ρ.ids.cnt = cnt ∧
          ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) ∧ ρ.rd.kv.cmp = γk.cmp ∧ ρ.rd.kv.rlog = γk.rlog ∧
          ρ.rd.kv.cret = γk.cret ∧ ρ.rd.kv.lm = γk.lm ∧ ρ.ids.wn = γk.ids.wn ∧ ρ.ids.fs = γk.ids.fs ∧ ρ.ids.inc = 0 ∧
          ρ.ids.gen = γk.ids.gen ∧ kvCongr ρ.rd.kv γk⌝ ∗
        kvInv ⟨γ, [], W64 0⟩ ρ.rd.kv ∗ idShare ρ.ids ∗ srvReadNamesFreshNK ρ.rd ∗
        idWaitTok ρ.ids :=
  srvMemberBoot_allocK γ cnt γk id cok 0 hpfx hpo

end alloc

end EtcdGrove
end Perennial

#print axioms Perennial.EtcdGrove.newServerNames_alloc
#print axioms Perennial.EtcdGrove.srvClusterBoot_alloc
#print axioms Perennial.EtcdGrove.srvMemberBoot_alloc
#print axioms Perennial.EtcdGrove.srvMemberBoot_allocK
