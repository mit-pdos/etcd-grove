/-
**The ghost allocations `NewServer.specM true` takes** (the auth plan's E2z, 2026-10-26;
`notes/decisions.md`, "E2z of the auth plan"): `NewServerAlloc.lean`'s, with the mode-`on` KV
invariant (`kvInv`, E2q) at the start chain with auth on, so a caller of `server_new_auth_on`
can build its precondition: the cluster's resources (`srvClusterBootOn_alloc`: the KV invariant
allocated at the bootstrap log by `kvInvOn_alloc_boot`) and a member's names
(`srvMemberBootOn_alloc`), each the mode-off one's with `kvInvOff` replaced by
`kvInv _ _` and the start chain `alarmChain true false false`. (2026-10-27: over raft's
node API; raft's allocation continuation and its standing update for raft's own entries are gone:
the server's log holds the requested entries only.)

**Additive.** Nothing in `NewServerAlloc.lean` changes; the examples keep allocating with it.

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerAlloc
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposeOn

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

/-- **A new cluster's resources, for the servers, in the mode `on`** (`srvClusterBoot_alloc`'s: the
same, with the mode-`on` KV invariant from `srvAuthSt0` and the start chain with auth on; 2026-10-27:
over raft's node API): a static cluster of the peers `ps` from the bootstrap log `boot`
(`cluster_alloc` with leader transfer off and no snapshot's data vouched for), the server's raft
names over it (`srvLogInv_alloc`, at the `MemoryStorage` registry `reg` and the members' snapshot
directories) with the server's raft invariant (`srvRaftLogInv`: the cluster's kind, its allocation
`readyFits`, started from the bootstrap log), the KV
invariant at the bootstrap log (`kvInv_alloc_boot`) with the client's view of the auth history
(`authHistView`, at the start's state: the auth-mode merge's 5b), the cluster's claims at the claimers' facts
`Φs` (the caller's: a member's at its prefix), with the reserved id `0`, the proposals' mint, the
read contexts, and each member's share: its prefix's entry of the claims, `2 ^ 48` of the
cluster's read credits, its boot token and its snapshot directory. The pure premises (D21e (A),
`nonissues/etcd-request-id-member-prefix.md`): the members' ids' 16 low bits are distinct and not
`0`; every bootstrap conf change of id `0`, one `applyConfChange` takes (`ccBootOk`).
(2026-11-09, raft-entsize [r3a]/[r3a']: the boot premises as one `BootCore`, which adds the bound
on the boot entries, `bootDataOk`, from which (2026-11-10) the allocation passes `maxData = some 2^30`.)
(Auth-lease S3c, decision C6, 2026-11-15: at the cluster's lease mode `lm`, grant prefix `gp` and grant
prefixes `gps`, as `srvClusterBoot_alloc`'s; until then at the lease mode `none`, the post's `γk.lg = false`.) -/
theorem srvClusterBootOn_alloc (ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry)
    (xs : w64 → GName) (reg : GName)
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61)
    (Hbc : BootCore ps ctxs boot) (Hnd : ps.Nodup) (Hne : ps ≠ []) (Hnz : W64 0 ∉ ps)
    -- (auth-lease S3c, decision C6) the cluster's lease mode, grant prefix and grant prefixes, as
    -- `srvClusterBoot_alloc`'s (lease-mono3 step 2)
    (lm : lease.Mode := .none) (gp : w64 := 0) (gps : List w64 := [gp])
    (hgps : lm = .revocable → gp ∈ gps ∧ (gps.map (· &&& leaseIdMask)).Nodup :=
      by first | exact fun h => nomatch h | exact fun _ => ⟨List.mem_singleton_self _, (by simp)⟩)
    -- (auth-lease S4, D-k) raft's no-snapshot mode, the caller's choice (`cluster_alloc_ns`'s)
    (ns : Bool := false)
    -- (no-mode N3 m5a) the deployment's auth setting (`KVNames.au`, the caller's), and the cluster's
    -- workload pin (FIT (A) step 2, `srvClusterBoot_allocGW`'s), none in a deployment that may enable auth
    (au : Bool := false) (wl : Option KVWl := none)
    (hwlau : au = true → wl = none := by first | exact fun h => nomatch h | exact fun _ => rfl)
    -- (#90 pg3) the KV names' lease timing names and constants, the caller's
    (lt : LeaseTimeNames := {})
    -- (#90 pg25, S7a) the KV names' clock name, the caller's (its guarded mirror the premise)
    (clk : GName := 0)
    -- (#90 pg77 (d), pg79) the promotion extension of the KV names' constants not negative (`kvInv`'s last
    -- conjunct; the deployments' `D = 10^9`, `lease.minTTLCfg_of`)
    (hD : 0 ≤ lt.D := by decide)
    -- (#90 lease-timing, ledger Session 63) in a cap deployment the minimum TTL at most `MaxLeaseTTL` (`kvInv`'s
    -- last conjunct); every deployment so far has `cap = false`
    (hcapmt : lt.cap = true → sint.Z lt.mt ≤ 946080000 := by first | (intro h; simp at h; done) | assumption)
    -- (#90 lease-timing, ttl-cap) a cap deployment has auth on (`kvInv`'s last conjunct)
    (hcapau : lt.cap = true → au = true := by first | (intro h; simp at h; done) | assumption) :
    ⊢ (⌜lm = .revocable⌝ -∗ leasetiming.clockTieXc clk) -∗ bootMarshal (GF := GF) ps ctxs (LogEntry.toEntries boot 0) ={⊤}=∗
      ∃ (γ : SrvRaft) (issued cnt wn fs gen : GName) (γk : KVNames),
        ⌜γ.vs = ps ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧ γ.boot = LogEntry.toEntries boot 0 ∧ γ.reg = reg ∧
          γk.c0 = W64 0 ∧ γk.ch0 = apply.alarmChain true false false ∧ γk.log0 = [[], []] ∧
          γk.ids.issued = issued ∧ γk.ids.cnt = cnt ∧ γk.ids.wn = wn ∧ γk.ids.fs = fs ∧ γk.ids.gen = gen ∧
          γk.lm = lm ∧ γk.ids.pfx = gp ∧ γk.gps = gps ∧
          -- (F7 S13) the KV names' raft log is raft's (`kvInv` does not say it)
          γk.rlog = γ.log ∧
          -- (no-mode N3 m5a) the deployment's auth setting the caller's; (#90 pg3) the lease timing names the caller's
          γk.au = au ∧ (γk.lt.D = lt.D ∧ γk.lt.mt = lt.mt)⌝ ∗
        -- (auth-lease S4, D-k) in raft's no-snapshot mode exactly when `ns` (`cluster_alloc_ns`'s)
        ⌜clusterNoSnap γ.cl ↔ ns = true⌝ ∗
        srvRaftLogInv (⟨γ, [], W64 0⟩ : ServerRaftNames) ∗
        kvInv ⟨γ, [], W64 0⟩ γk ∗
        -- (#90 R2, design (d)) the cluster's KV-names pin
        srvKvPin γ γk ∗
        -- (no-mode N3 m5a) the cluster's workload pin
        kvWlIs γk wl ∗
        -- (m4, m5a) the other half of the KV state the clients', unless the share invariant's (a granting
        -- cluster with auth off; #90: no share invariant since the deposits' port, the proofs give it in every mode)
        (if γk.lg = true ∧ γk.au = false then iprop(True) else
          etcdKV γk (kvStateOf (kvModel γk (bootEntries γ.boot)))) ∗
        -- (5b) the client's view of the auth history, at the start
        authHistView γk [srvAuthSt0] ∗
        idClusterInv issued cnt wn fs gen srvFloorFacts ∗ (W64 0) ↪[issued]□ (none : Option IdClaimV) ∗
        srvPropMint ⟨γ, [], W64 0⟩ γk.ids ∗ srvRdCtxInv ⟨γ, [], W64 0⟩ issued ∗
        ([∗list] id ∈ ps, ((idPfxOf (W16 (uint.Z id)), 0) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗
          idKeyFactAt fs (idPfxOf (W16 (uint.Z id)), 0) (xs (idPfxOf (W16 (uint.Z id)))) ∗
          -- (2026-11-01, durability layer 4) with its durable state at `RaftState.init` and its
          -- vacant id (`cluster_alloc`'s, `StartNode`'s premises)
          (nodeBoot γ.cl srvClusterN ps ctxs id ∗ raftState γ.cl id RaftState.init ∗
            nodeVacant γ.cl id) ∗
          -- (2026-10-26, D22 J2) and its snapshot directory, empty (`SrvRaft.snapLoc`)
          ∃ γd : GName, ⌜γ.snapLoc id = some γd⌝ ∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit))) ∗
        -- (linkv-txn stage B1, 2026-10-20) each member's entry of the registries' map
        ([∗list] id ∈ ps, idWaitTokAt wn (idPfxOf (W16 (uint.Z id)), 0)) ∗
        -- (etcd-dist D7) each member's prefix's facts' invariant (one process: here)
        ([∗list] id ∈ ps, idPfxInv gen (idPfxOf (W16 (uint.Z id)))) ∗
        -- (#90 pg13, S6-b option (1)) each member's registration right as the claims' spender, minted here
        [∗list] id ∈ ps, spRight γk id := by
  letI := srvAnyStor (GF := GF)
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
  iintro #Htie #Hmarsh
  imod (idCluster_alloc (GF := GF) (idPfxsOf ps) srvFloorFacts xs ⊤ Hpnd Hok)
    with ⟨%issued, %cnt, %wn, %fs, %gen, #Hcl, #H0, Hps, Htoks⟩
  imod (idPfxInvs_alloc (GF := GF) gen (fun p : w64 => p) ⊤ (idPfxsOf ps)) $$ Htoks with Hpis
  -- (R2c) each member's first key: its list, its registry cell, its facts' parameter
  ihave ⟨Hps, Hrest⟩ := (BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).1 $$ Hps
  ihave ⟨Hwns, Hfs⟩ := (BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).1 $$ Hrest
  imod (snapDirs_alloc (GF := GF) ps Hnd) with ⟨%sl, Hsd⟩
  -- the node API's cluster from the bootstrap log, proposals not duplicated
  -- (raft-entsize §2) the cluster's bound on proposed data, `2^30`, met by the boot entries
  -- (`BootCore`'s `bootDataOk`)
  imod (cluster_alloc_ns (GF := GF) srvClusterN ps ctxs boot false sl (some (2 ^ 30)) ⊤ ns (fun _ => hbne)
      Hrb Hne Hnd Hnz (by omega) (fun _ => HB) (fun _ h => by cases h; omega)
      (fun _ h e he => by cases h; have := Hbc.data e he; unfold bootCtxMax at this; omega)) $$ [Hmarsh]
    with ⟨%cl, ⟨%Hdup, %Hcsl, %Hbl, %Hmd, %Hns⟩, %HtrC, Hops, Hctxs, #Hst, Hdec, #Hca0, Hsm, Hslots, Hboots⟩
  · rw [if_neg hbne]; iexact Hmarsh
  isimp only [hbne, ↓reduceIte] at Hboots
  icases Hboots with ⟨#Hbl0c, Hboots⟩
  imod confPolicy_alloc cl srvConfN (srvRule (W64 0) (LogEntry.toEntries boot 0)) ⊤ $$ Hdec
    with #Hpol
  imod (inv_alloc srvSnapsN ⊤ (srvSnapsReg (GF := GF) cl)) $$ [Hsm] with #Hsinv
  · inext; iapply srvSnapsReg_nil; iexact Hsm
  -- (#90 R2, design (d)) the cluster's KV-names pin's name, its value set once the KV names are built below
  imod (dghostVar_alloc (GF := GF) (⟨0, W64 0, apply.alarmChain true false false, [[], []], 0, 0,
    ⟨issued, cnt, 0, gp, wn, 0, fs, 0, gen⟩, 0, 0, 0, lm, gps, 0, au, 0, 0, clk, 0, lt⟩ : KVNames))
    with ⟨%γkp, Hkp⟩
  -- the server's raft names over it, its log of requested entries at the bootstrap log
  imod (srvLogInv_alloc (GF := GF) cl ps (srvRule (W64 0) (LogEntry.toEntries boot 0))
      (LogEntry.toEntries boot 0) reg sl true lt.mt (bootEntries (LogEntry.toEntries boot 0)) ⊤
      hidx hnf hnn hccL γkp) $$ [Hops]
    with ⟨%γ, %Hγ, #Hli, HL, #Hlb0, Hfresh, Hrdf⟩
  · rw [bootEntries_toLE]; iexact Hops
  obtain ⟨hcl, hvs, hrule, hbt, hreg, hsl, hao, hmtγ, hkvp⟩ := Hγ
  ihave #Hfits : iprop(letI := srvStor (GF := GF) γ; readyFits (GF := GF) cl srvClusterN) $$ []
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
  -- the mode-`on` KV invariant at the bootstrap log
  imod (mono_list_own_alloc (GF := GF) [srvAuthSt0]) with ⟨%γh, Hh, -⟩
  let γk00 : KVNames := ⟨0, W64 0, apply.alarmChain true false false, [[], []], 0, 0,
    ⟨issued, cnt, 0, gp, wn, 0, fs, 0, gen⟩, γh, γ.log, 0, lm, gps, 0, au, 0, 0, clk, 0, lt⟩
  -- (no-mode N3 m5a) the cluster's workload pin
  imod (kvWlIs_alloc (GF := GF) γk00 wl) with ⟨%gw, #Hpin⟩
  let γk0 : KVNames := { γk00 with wlg := gw }
  imod ghostVar_alloc (GF := GF) (kvStateOf (kvModel γk0 (bootEntries γ.boot)))
    with ⟨%γst, Hstv⟩
  -- (#90, ported from `lease-kvswitch`) the deposits' variable, at no id
  imod ghostVar_alloc (GF := GF) ([] : List w64) with ⟨%γdep, Hdepv⟩
  -- (#90, the promise ghost's S4) the lease timing's names: the promises' map, the promotion records' map and the
  -- registrations' list, empty (`leaseTimeInvK_alloc`)
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := GName) with ⟨%γlp, Hlp⟩
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Rat × GName) with ⟨%γpr, Hpr⟩
  imod (mono_list_own_alloc (GF := GF) ([] : List (Rat × List w64))) with ⟨%γrg, Hrg, -⟩
  -- (#90, the promise ghost's S6) the epoch owners' map and the spenders' map, empty (`eoInvK_init`)
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Option GName) with ⟨%γeo, Heo⟩
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Option GName) with ⟨%γsp, Hsp⟩
  -- (#90 pg55, S8c) the grant stamps' map and the grant-once tokens' names, empty (`gsInvK_init`)
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Rat) with ⟨%γgs, Hgs⟩
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := GName) with ⟨%γgo, Hgo⟩
  -- (#90 D3) the revoke rights' map, empty (`gsInvK_init`)
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Unit) with ⟨%γrt, Hrt⟩
  let lt1 : LeaseTimeNames := { γk0.lt with pr := γpr, rg := γrg, eo := γeo, sp := γsp, gs := γgs, go := γgo }
  let γk : KVNames := { γk0 with st := γst, dep := γdep, lp := γlp, rt := γrt, lt := lt1 }
  -- (#90 R2, design (d)) the pin set to the cluster's KV names, and discarded (`srvClusterBootOn_allocG`'s)
  imod (dghostVar_update (GF := GF) γk γkp _) $$ Hkp with Hkp
  imod (dghostVar_persist (GF := GF) γkp 1 γk) $$ Hkp with #Hkp
  ihave #Hkvp : srvKvPin (GF := GF) γ γk $$ []
  · iunfold srvKvPin; rw [hkvp]; iexact Hkp
  imod (leaseTimeInvK_alloc (GF := GF) γk ⟨γ, [], W64 0⟩ ⊤) $$ Htie Hlp Hpr Hrg with #Hlti
  -- (#90 pg13) the members' registration rights, minted with the cluster's names (`srvClusterBootOn_allocG`'s)
  imod (spRights_alloc (GF := GF) γk ps ∅ Hnd (fun _ _ => rfl)) $$ Hsp with ⟨%S, Hsp, Hspr⟩
  have hm : kvModel γk (bootEntries γ.boot) =
      kvModel γk0 (bootEntries γ.boot) := rfl
  have hpe : kvWlIs (GF := GF) { γk00 with wlg := gw } wl = kvWlIs γk wl := rfl
  rw [hpe]
  imod (kvInvOn_alloc_boot (GF := GF) ⟨γ, [], W64 0⟩ γk ps ⊤ rfl rfl
      (by show srvBootLogOk ps γ.boot; rw [hbt]; exact hboot)
      (fun e he => by
        show ccIdOf e.Data' = W64 0 ∧ ccBootOk γ.cfg e.Data'
        unfold SrvRaft.cfg
        rw [hvs]
        exact hcc e (by rw [← hbt]; exact he))
      rfl rfl (by simp [γk, γk0, γk00])
      (by intro cs hcs; simp only [γk, γk0, γk00, List.mem_cons, List.not_mem_nil, _root_.or_false] at hcs
          rcases hcs with rfl | rfl <;> simp)
      (mvcc.LogPutsLe.empties _)
      ⟨by simp [γk, γk0, γk00], by rw [hbt]; unfold LogEntry.toEntries; simp; omega⟩
      hgps (wl := wl)
      (hwl := fun w _ cs hcs => by
        simp only [γk, γk0, γk00, List.mem_cons, List.not_mem_nil, _root_.or_false] at hcs
        rcases hcs with rfl | rfl <;> (intro k v l h; simp at h))
      (hwlau := hwlau) (hmt := hmtγ.symm) (hD := hD) (hcapmt := hcapmt) (hcapau := hcapau))
    $$ [HL] [Hstv] Hh Hpin Hdepv Hlti Heo Hsp Hgs Hgo Hrt with ⟨#Hkv, Hetcd, Hhv⟩
  · simp only [hbt]; iexact HL
  · rw [hm]; iexact Hstv
  -- the mints
  imod (srvPropMint_alloc ⟨γ, [], W64 0⟩ γk.ids ⊤) $$ Hfresh with #Hpm
  imod (srvRdCtxInv_alloc ⟨γ, [], W64 0⟩ issued ⊤) $$ Hrdf [Hctxs] with #Hrc
  · simp only [hcl]; iexact Hctxs
  -- (#90, ported from `lease-kvswitch`) the KV invariant gives the clients' half in every mode now (no share
  -- invariant); the statement's `if` kept for its callers
  ihave Hetcd : iprop(if γk.lg = true ∧ γk.au = false then iprop(True) else
      etcdKV γk (kvStateOf (kvModel γk (bootEntries γ.boot)))) $$ [Hetcd]
  · split
    · itrivial
    · iexact Hetcd
  imodintro
  iexists γ, issued, cnt, wn, fs, gen, γk
  iframe Hsrl Hkv Hkvp Hpin Hetcd Hhv Hcl H0 Hpm Hrc Hspr
  isplitr
  · ipureintro
    exact ⟨hvs, hrule, hbt, hreg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  isplitr
  · ipureintro; rw [hcl]; exact Hns
  isplitl [Hps Hfs Hsd Hboots Hslots]
  · iapply (BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).2
    ihave Hbc : iprop([∗list] id ∈ ps, ((nodeBoot γ.cl srvClusterN ps ctxs id ∗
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
  have hpi : ([∗list] p ∈ idPfxsOf ps, idPfxInv (GF := GF) gen p) =
      ([∗list] id ∈ ps, idPfxInv (GF := GF) gen (idPfxOf (W16 (uint.Z id)))) := by
    unfold idPfxsOf; rw [BigSepL.bigSepL_map]
  rw [← hpi]
  iexact Hpis

/-- **A member's names and share in the mode `on`** (`srvMemberBoot_alloc`'s): the mode-`on` KV
invariant at its names, as `NewServer.specM true`'s `kvInv`. -/
theorem srvMemberBootOn_alloc (γ : SrvRaft) (cnt : GName) (γk : KVNames) (id : w64)
    (cok : GName)
    -- (auth-lease S3a, as `srvMemberBoot_alloc`'s since lease-mono3 step 2: `kvInv` keeps the grant
    -- ids' claim rights) in the revocable mode the member's prefix is one of the cluster's grant
    -- prefixes, and the cluster's names meet the grant prefixes' condition
    (hpfx : γk.lm = .revocable → idPfxOf (W16 (uint.Z id)) ∈ γk.gps) (hpo : kvPfxOk γk) :
    ⊢ kvInv (GF := GF) ⟨γ, [], W64 0⟩ γk -∗
      (idPfxOf (W16 (uint.Z id)), 0) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) -∗
      idWaitTokAt γk.ids.wn (idPfxOf (W16 (uint.Z id)), 0) ==∗
      ∃ ρ : ReqNames,
        ⌜ρ.rd.raft = ⟨γ, [], W64 0⟩ ∧ ρ.rd.kv.st = γk.st ∧ ρ.rd.kv.c0 = γk.c0 ∧
          ρ.rd.kv.ch0 = γk.ch0 ∧ ρ.rd.kv.log0 = γk.log0 ∧
          ρ.rd.kv.cok = cok ∧ ρ.ids.issued = γk.ids.issued ∧ ρ.ids.cnt = cnt ∧
          ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) ∧ ρ.rd.kv.hist = γk.hist ∧
          ρ.rd.kv.lm = γk.lm ∧
          ρ.ids.wn = γk.ids.wn ∧ ρ.ids.fs = γk.ids.fs ∧ ρ.ids.inc = 0 ∧ ρ.ids.gen = γk.ids.gen ∧
          -- (F7 S2, 2026-11-26) the read names' KV names `kvCongr` to the cluster's (`srvMemberBoot_alloc`'s)
          kvCongr ρ.rd.kv γk ∧
          -- (no-mode N3 m5a) the deployment's auth setting the cluster's
          ρ.rd.kv.au = γk.au⌝ ∗
        kvInv ⟨γ, [], W64 0⟩ ρ.rd.kv ∗ idShare ρ.ids ∗
        srvReadNamesFreshNK ρ.rd ∗ srvLateFresh ρ ∗ idWaitTok ρ.ids := by
  iintro #Hkv Hp Hwt
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Unit) with ⟨%γsl, Hsl⟩
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Unit) with ⟨%γpd, Hpend⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%cursor, Hcursor, -⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γa, Ha, -⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γc, Hc, -⟩
  imod ghostVar_alloc (GF := GF) ((null, ⟨γa, γa⟩) : Loc × NeedNames) with ⟨%γn, Hn⟩
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := mvcc.Log) with ⟨%γl, Hl⟩
  imod ghostVar_alloc (GF := GF) false with ⟨%γp, Hpd⟩
  imod ghostVar_alloc (GF := GF) γk.log0.length with ⟨%γhi, Hhi⟩
  imod dghostVar_alloc (GF := GF) (none : Option SrvLate) with ⟨%γlw, Hlw⟩
  imodintro
  iexists ⟨0, ⟨cursor, γa, γc, γn, γl, γp, ⟨γ, [], W64 0⟩,
    ⟨γk.st, γk.c0, γk.ch0, γk.log0, cok, γhi,
      ⟨γk.ids.issued, cnt, γsl, idPfxOf (W16 (uint.Z id)), γk.ids.wn, 0, γk.ids.fs, γpd, γk.ids.gen⟩, γk.hist, γk.rlog, γk.cret, γk.lm, γk.gps, γk.wlg, γk.au, γk.lp, γk.rt, γk.clk, γk.dep, γk.lt⟩⟩, γlw⟩
  isplitr
  · ipureintro
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        ⟨fun _ => hpo, fun _ h => ⟨hpfx h, (hpo h).2⟩⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  isplitr
  · dsimp only
    rw [kvInvOn_congr _ ⟨γk.st, γk.c0, γk.ch0, γk.log0, cok, γhi,
      ⟨γk.ids.issued, cnt, γsl, idPfxOf (W16 (uint.Z id)), γk.ids.wn, 0, γk.ids.fs, γpd, γk.ids.gen⟩, γk.hist, γk.rlog, γk.cret, γk.lm, γk.gps, γk.wlg, γk.au, γk.lp, γk.rt, γk.clk, γk.dep, γk.lt⟩ γk
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        ⟨fun _ => hpo, fun _ h => ⟨hpfx h, (hpo h).2⟩⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
    iexact Hkv
  isplitl [Hp Hsl Hpend]
  · iunfold idShare
    iframe Hp Hsl Hpend
  isplitr [Hwt Hlw]
  · iunfold srvReadNamesFreshNK
    iframe Hcursor Ha Hc Hl Hpd Hhi
    iexists _
    iexact Hn
  isplitl [Hlw]
  · iunfold srvLateFresh
    iexact Hlw
  iexact Hwt

end alloc

section allocG
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- (F7 S2) **`srvClusterBootOn_alloc` over the global ghost state** (`srvClusterBoot_allocG`'s
counterpart in the auth mode on): `srvClusterBoot_allocG` with its KV part from
`srvClusterBootOn_alloc`: the mode-`on` KV invariant from `srvAuthSt0` (`kvInvOn_alloc_boot`), the
start chain with auth on, the retention `0`, the client's `etcdKV` and
view of the auth history (`authHistView`) at the start. -/
theorem srvClusterBootOn_allocG (ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry)
    (xs : w64 → GName) (reg : GName)
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61)
    (Hbc : BootCore ps ctxs boot) (Hnd : ps.Nodup) (Hne : ps ≠ []) (Hnz : W64 0 ∉ ps) (lm : lease.Mode := .none) (gp : w64 := 0)
    -- (lease-mono3 step 2, 2026-11-14) the cluster's grant prefixes `gps`, with the prefix `gp`
    -- among them and distinct after `LeaseGrant`'s mask in the revocable mode (`kvPfxOk`)
    (gps : List w64 := [gp])
    (hgps : lm = .revocable → gp ∈ gps ∧ (gps.map (· &&& leaseIdMask)).Nodup :=
      by first | exact fun h => nomatch h | exact fun _ => ⟨List.mem_singleton_self _, (by simp)⟩)
    -- (auth-lease S4, D-k) raft's no-snapshot mode, the caller's choice (`cluster_alloc_ns`'s)
    (ns : Bool := false)
    -- (no-mode N3 m5a) the deployment's auth setting (`KVNames.au`, the caller's), and the cluster's
    -- workload pin (FIT (A) step 2, `srvClusterBoot_allocGW`'s), none in a deployment that may enable auth
    (au : Bool := false) (wl : Option KVWl := none)
    (hwlau : au = true → wl = none := by first | exact fun h => nomatch h | exact fun _ => rfl)
    -- (#90, the clock tie's mirror) the KV names' clock name, the caller's (`srvClusterBoot_allocGW`'s)
    (clk : GName := 0)
    -- (#90, the promise ghost's S3b) the KV names' lease timing names and constants (`KVNames.lt`), the caller's
    (lt : LeaseTimeNames := {})
    -- (#90 pg77 (d), pg79) the promotion extension of the KV names' constants not negative (`kvInv`'s last
    -- conjunct; the deployments' `D = 10^9`, `lease.minTTLCfg_of`)
    (hD : 0 ≤ lt.D := by decide)
    -- (#90 lease-timing, ledger Session 63) in a cap deployment the minimum TTL at most `MaxLeaseTTL` (`kvInv`'s
    -- last conjunct); every deployment so far has `cap = false`
    (hcapmt : lt.cap = true → sint.Z lt.mt ≤ 946080000 := by first | (intro h; simp at h; done) | assumption)
    -- (#90 lease-timing, ttl-cap) a cap deployment has auth on (`kvInv`'s last conjunct)
    (hcapau : lt.cap = true → au = true := by first | (intro h; simp at h; done) | assumption) :
    ⊢ (⌜lm = .revocable⌝ -∗ leasetiming.clockTieXc clk) -∗ |={⊤}=> ∃ (γ : SrvRaft) (issued cnt wn fs gen : GName) (γk : KVNames),
        ⌜γ.vs = ps ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧ γ.boot = LogEntry.toEntries boot 0 ∧ γ.reg = reg ∧
          γk.c0 = W64 0 ∧ γk.ch0 = apply.alarmChain true false false ∧ γk.log0 = [[], []] ∧
          γk.ids.issued = issued ∧ γk.ids.cnt = cnt ∧ γk.ids.wn = wn ∧ γk.ids.fs = fs ∧ γk.ids.gen = gen ∧
          γk.cret = 0 ∧ γk.lm = lm ∧ γk.ids.pfx = gp ∧ γk.gps = gps ∧
          -- (F7 S13) the KV names' raft log is raft's (`kvInv` does not say it)
          γk.rlog = γ.log ∧
          -- (no-mode N3 m5a) the deployment's auth setting the caller's
          γk.au = au ∧ γk.clk = clk ∧ (γk.lt.D = lt.D ∧ γk.lt.mt = lt.mt) ∧
          -- (#90 P3b C2h) the KV names' cap the caller's
          γk.lt.cap = lt.cap⌝ ∗
        -- (auth-lease S4, D-k) in raft's no-snapshot mode exactly when `ns` (`cluster_alloc_ns`'s;
        -- until then `¬ clusterNoSnap γ.cl`, the `ns = false` instance)
        ⌜clusterNoSnap γ.cl ↔ ns = true⌝ ∗
        srvRaftLogInv (⟨γ, [], W64 0⟩ : ServerRaftNames) ∗
        kvInv ⟨γ, [], W64 0⟩ γk ∗
        -- (#90 R2, design (d)) the cluster's KV-names pin
        srvKvPin γ γk ∗
        -- (no-mode N3 m5a) the cluster's workload pin
        kvWlIs γk wl ∗
        -- (m4, m5a) the other half of the KV state the clients', unless the share invariant's (a granting
        -- cluster with auth off; #90: no share invariant since the deposits' port, the proofs give it in every mode)
        (if γk.lg = true ∧ γk.au = false then iprop(True) else
          etcdKV γk (kvStateOf (kvModel γk (bootEntries γ.boot)))) ∗
        -- (5b) the client's view of the auth history, at the start
        authHistView γk [srvAuthSt0] ∗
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
        ([∗list] id ∈ ps, idPfxTok gen (idPfxOf (W16 (uint.Z id)))) ∗
        -- (#90 pg11, S6-b option (1)) each member's registration right as the claims' spender, minted once
        [∗list] id ∈ ps, spRight γk id := by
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
  iintro #Htie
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
  -- (#90 R2, design (d)) the cluster's KV-names pin's name, its value set once the KV names are built below
  imod (dghostVar_alloc (GF := GF) (⟨0, W64 0, apply.alarmChain true false false, [[], []], 0, 0,
    ⟨issued, cnt, 0, gp, wn, 0, fs, 0, gen⟩, 0, 0, 0, lm, gps, 0, au, 0, 0, clk, 0, lt⟩ : KVNames))
    with ⟨%γkp, Hkp⟩
  -- the server's raft names over it, its log of requested entries at the bootstrap log
  imod (srvLogInv_alloc (GF := GF) cl ps (srvRule (W64 0) (LogEntry.toEntries boot 0))
      (LogEntry.toEntries boot 0) reg sl true lt.mt (bootEntries (LogEntry.toEntries boot 0)) ⊤
      hidx hnf hnn hccL γkp) $$ [Hops]
    with ⟨%γ, %Hγ, #Hli, HL, #Hlb0, Hfresh, Hrdf⟩
  · rw [bootEntries_toLE]; iexact Hops
  obtain ⟨hcl, hvs, hrule, hbt, hreg, hsl, hao, hmtγ, hkvp⟩ := Hγ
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
  -- the mode-`on` KV invariant at the bootstrap log (`srvClusterBootOn_alloc`'s)
  imod (mono_list_own_alloc (GF := GF) [srvAuthSt0]) with ⟨%γh, Hh, -⟩
  let γk00 : KVNames := ⟨0, W64 0, apply.alarmChain true false false, [[], []], 0, 0,
    ⟨issued, cnt, 0, gp, wn, 0, fs, 0, gen⟩, γh, γ.log, 0, lm, gps, 0, au, 0, 0, clk, 0, lt⟩
  -- (no-mode N3 m5a) the cluster's workload pin
  imod (kvWlIs_alloc (GF := GF) γk00 wl) with ⟨%gw, #Hpin⟩
  let γk0 : KVNames := { γk00 with wlg := gw }
  imod ghostVar_alloc (GF := GF) (kvStateOf (kvModel γk0 (bootEntries γ.boot)))
    with ⟨%γst, Hstv⟩
  -- (#90, ported from `lease-kvswitch`) the deposits' variable, at no id
  imod ghostVar_alloc (GF := GF) ([] : List w64) with ⟨%γdep, Hdepv⟩
  -- (#90, the promise ghost's S4) the lease timing's names: the promises' map, the promotion records' map and the
  -- registrations' list, empty (`leaseTimeInvK_alloc`)
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := GName) with ⟨%γlp, Hlp⟩
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Rat × GName) with ⟨%γpr, Hpr⟩
  imod (mono_list_own_alloc (GF := GF) ([] : List (Rat × List w64))) with ⟨%γrg, Hrg, -⟩
  -- (#90, the promise ghost's S6) the epoch owners' map and the spenders' map, empty (`eoInvK_init`)
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Option GName) with ⟨%γeo, Heo⟩
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Option GName) with ⟨%γsp, Hsp⟩
  -- (#90 pg55, S8c) the grant stamps' map and the grant-once tokens' names, empty (`gsInvK_init`)
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Rat) with ⟨%γgs, Hgs⟩
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := GName) with ⟨%γgo, Hgo⟩
  -- (#90 D3) the revoke rights' map, empty (`gsInvK_init`)
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Unit) with ⟨%γrt, Hrt⟩
  let lt1 : LeaseTimeNames := { γk0.lt with pr := γpr, rg := γrg, eo := γeo, sp := γsp, gs := γgs, go := γgo }
  let γk : KVNames := { γk0 with st := γst, dep := γdep, lp := γlp, rt := γrt, lt := lt1 }
  -- (#90 R2, design (d)) the pin set to the cluster's KV names, and discarded
  imod (dghostVar_update (GF := GF) γk γkp _) $$ Hkp with Hkp
  imod (dghostVar_persist (GF := GF) γkp 1 γk) $$ Hkp with #Hkp
  ihave #Hkvp : srvKvPin (GF := GF) γ γk $$ []
  · iunfold srvKvPin; rw [hkvp]; iexact Hkp
  imod (leaseTimeInvK_alloc (GF := GF) γk ⟨γ, [], W64 0⟩ ⊤) $$ Htie Hlp Hpr Hrg with #Hlti
  -- (#90 pg11) the members' registration rights, minted with the cluster's names
  imod (spRights_alloc (GF := GF) γk ps ∅ Hnd (fun _ _ => rfl)) $$ Hsp with ⟨%S, Hsp, Hspr⟩
  have hm : kvModel γk (bootEntries γ.boot) =
      kvModel γk0 (bootEntries γ.boot) := rfl
  have hpe : kvWlIs (GF := GF) { γk00 with wlg := gw } wl = kvWlIs γk wl := rfl
  rw [hpe]
  imod (kvInvOn_alloc_boot (GF := GF) ⟨γ, [], W64 0⟩ γk ps ⊤ rfl rfl
      (by show srvBootLogOk ps γ.boot; rw [hbt]; exact hboot)
      (fun e he => by
        show ccIdOf e.Data' = W64 0 ∧ ccBootOk γ.cfg e.Data'
        unfold SrvRaft.cfg
        rw [hvs]
        exact hcc e (by rw [← hbt]; exact he))
      rfl rfl (by simp [γk, γk0, γk00])
      (by intro cs hcs; simp only [γk, γk0, γk00, List.mem_cons, List.not_mem_nil, _root_.or_false] at hcs
          rcases hcs with rfl | rfl <;> simp)
      (mvcc.LogPutsLe.empties _)
      ⟨by simp [γk, γk0, γk00], by rw [hbt]; unfold LogEntry.toEntries; simp; omega⟩
      hgps (wl := wl)
      (hwl := fun w _ cs hcs => by
        simp only [γk, γk0, γk00, List.mem_cons, List.not_mem_nil, _root_.or_false] at hcs
        rcases hcs with rfl | rfl <;> (intro k v l h; simp at h))
      (hwlau := hwlau) (hmt := hmtγ.symm) (hD := hD) (hcapmt := hcapmt) (hcapau := hcapau))
    $$ [HL] [Hstv] Hh Hpin Hdepv Hlti Heo Hsp Hgs Hgo Hrt with ⟨#Hkv, Hetcd, Hhv⟩
  · simp only [hbt]; iexact HL
  · rw [hm]; iexact Hstv
  -- the mints
  imod (srvPropMint_alloc ⟨γ, [], W64 0⟩ γk.ids ⊤) $$ Hfresh with #Hpm
  imod (srvRdCtxInv_alloc ⟨γ, [], W64 0⟩ issued ⊤) $$ Hrdf [Hctxs] with #Hrc
  · simp only [hcl]; iexact Hctxs
  -- (#90, ported from `lease-kvswitch`) the KV invariant gives the clients' half in every mode now (no share
  -- invariant); the statement's `if` kept for its callers
  ihave Hetcd : iprop(if γk.lg = true ∧ γk.au = false then iprop(True) else
      etcdKV γk (kvStateOf (kvModel γk (bootEntries γ.boot)))) $$ [Hetcd]
  · split
    · itrivial
    · iexact Hetcd
  imodintro
  iexists γ, issued, cnt, wn, fs, gen, γk
  iframe Hsrl Hkv Hkvp Hpin Hetcd Hhv Hcl H0 Hpm Hrc
  isplitr
  · ipureintro
    exact ⟨hvs, hrule, hbt, hreg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩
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
  iframe Htoks Hspr

end allocG

end EtcdGrove
end Perennial

#print axioms Perennial.EtcdGrove.srvClusterBootOn_alloc
#print axioms Perennial.EtcdGrove.srvMemberBootOn_alloc
