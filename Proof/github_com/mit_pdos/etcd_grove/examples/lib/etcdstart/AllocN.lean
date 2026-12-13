/-
**The ghost state an example's `Main` allocates before the members of a cluster of any size**
(the clusterN Scope, `notes/clusterN-scope.md`, 2026-11-15, its stage S2; the Scope's probes A-C).
Lean-first (no Rocq counterpart). `alloc3` for a list of members.

`allocN`: for the cluster of the members' ids `ids` (in the members' order), its peers `ps` in
`bootstrap`'s order (a permutation of the ids) and its bootstrap log (`BootCore`), each member's
start bundle (its name, its peer address, its optional client address) becomes its fresh bundle at
the raft network `γn` (the peer addresses reserved for the raft protocol, `netHttp_reserveL`), and
each member gets its ghost names (`MemberG`: its id, the cluster's names with its own storage
registry, its request names, its stand-in environment) with its `memberBoot`
(`newServerNames_allocL`, `srvClusterBoot_alloc`, `memberBoots_of`); the claimers' facts at a
member's prefix are its store's (`ΦsOf`, by the prefixes' distinctness). In the lease mode `none`
the client's `etcdKV` at the cluster's KV names `γk`, which every member's KV names agree with.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Alloc3
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.MembersDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerAllocOn
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Alloc3On
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.MemberNet
import all Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.StartRes

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcdstart

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **Every address of a list reserved for the raft protocol** (`netHttp_reserve3` for any number
of addresses; probe A): the network's HTTP side for every member, every listed peer URL answering the raft protocol
(`peerAddrsOk`, for `rafthttp.memberNet`, M1 2026-12-06), and for each address the right to listen at it
reserved for HTTP (its net protocols net/http's, 2026-11-24: `http.reserveAddr_at`) and its protocol (`http.httpProtoAtG`, #84 S3, 2026-12-04). -/
theorem netHttp_reserveLP (γn : NetNames GF) (As : List GoString) (hd0 : γn.dir 0 = [])
    (hhost : ∀ (i : w64) (h : GoString), go!"http://" ++ h ∈ γn.dir i → h ∈ As) :
    ⊢ inv streamRegN iprop(∃ m : GMap GName StreamKey, ghostMapAuth γn.reg 1 m) -∗
      leasehttp.renewRegInv γn.rnw -∗
      ([∗list] a ∈ As, netAddrFree a ∗ http.proxyOk a) ={⊤}=∗
      (□ ∀ lid : w64, netHttpOk γn lid) ∗ peerAddrsOk γn ∗
        [∗list] a ∈ As, http.httpAddrFree a ∗ http.httpProtoAtG a (raftProto (netRh γn)) := by
  have hres : ∀ (L : List GoString),
      ⊢ ([∗list] a ∈ L, netAddrFree (GF := GF) a ∗ http.proxyOk (GF := GF) a) ={⊤}=∗
        (□ ∀ h, ⌜h ∈ L⌝ -∗ http.httpProtoAt h (raftProto (netRh γn))) ∗
        [∗list] a ∈ L, http.httpAddrFree a ∗ http.httpProtoAtG a (raftProto (netRh γn)) := by
    intro L
    induction L with
    | nil =>
      iintro -
      imodintro
      isplitl
      · iintro !> %h %hm
        simp at hm
      · iempintro
    | cons a L ih =>
      iintro Hfs
      ihave Hfs := BigSepL.bigSepL_cons.1 $$ Hfs
      icases Hfs with ⟨⟨Ha, Hf⟩, Hfs⟩
      imod (http.reserveAddr_at ⊤ a (raftProto (netRh γn)) (raftProto_srvOk _) (raftProto_namesOnlyOk _)) $$ Ha Hf with ⟨#Hat, Ha, Ho⟩
      imod ih $$ Hfs with ⟨#Hats, Hos⟩
      imodintro
      isplitr [Ha Ho Hos]
      · iintro !> %h %hm
        rcases List.mem_cons.1 hm with rfl | hm'
        · iexact Hat
        · iapply Hats $$ %h %hm'
      · iapply BigSepL.bigSepL_cons.2
        iframe
  iintro #Hreg #Hrnw Hfs
  imod (hres As) $$ Hfs with ⟨#Hats, Hos⟩
  imodintro
  iframe Hos
  isplitl
  · iintro !> %lid
    iapply netHttpOk_of_dir γn lid hd0 $$ [Hreg]
    iframe Hreg
    iintro !> %i %h %Hm
    iapply Hats $$ %h %(hhost i h Hm.2)
  · iapply peerAddrsOk_intro
    isplitr
    · iexact Hrnw
    iintro !> %i %h %Hm
    iapply Hats $$ %h %(hhost i h Hm)

/-- `netHttp_reserveLP` without the peer URLs' protocol (`peerAddrsOk`): today's `NewServer` arms' `#Hnet`. -/
theorem netHttp_reserveL (γn : NetNames GF) (As : List GoString) (hd0 : γn.dir 0 = [])
    (hhost : ∀ (i : w64) (h : GoString), go!"http://" ++ h ∈ γn.dir i → h ∈ As) :
    ⊢ inv streamRegN iprop(∃ m : GMap GName StreamKey, ghostMapAuth γn.reg 1 m) -∗
      leasehttp.renewRegInv γn.rnw -∗
      ([∗list] a ∈ As, netAddrFree a ∗ http.proxyOk a) ={⊤}=∗
      (□ ∀ lid : w64, netHttpOk γn lid) ∗
        [∗list] a ∈ As, http.httpAddrFree a ∗ http.httpProtoAtG a (raftProto (netRh γn)) := by
  iintro #Hreg #Hrnw Hfs
  imod (netHttp_reserveLP γn As hd0 hhost) $$ Hreg Hrnw Hfs with ⟨#Hn, -, Hos⟩
  imodintro
  isplitr [Hos]
  · iexact Hn
  · iexact Hos

end alloc

section allocG1
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **Each member's names chosen before its `NewServer`, as functions of its id** (probe B): its
store's names, its certificate and revision maps and its storage registry. -/
theorem newServerNames_allocL (ps : List w64) (hnd : ps.Nodup) :
    ⊢ |==> ∃ (idx : w64 → srvApi.KVSNames) (cok rev reg : w64 → GName),
      [∗list] id ∈ ps, srvApi.newServerStoreFreshA (GF := GF) (idx id) ∗
        ghostMapAuth (cok id) 1 (∅ : GMap w64 mvcc.Log) ∗
        ghostMapAuth (rev id) 1 (∅ : GMap w64 Unit) ∗
        ghostMapAuth (reg id) 1 (∅ : GMap Loc MemStorNamesRec) := by
  let idx0 : srvApi.KVSNames := ⟨default, default, default, default⟩
  induction ps with
  | nil =>
    istart
    imodintro
    iexists (fun _ => idx0), (fun _ => default), (fun _ => default),
      (fun _ => default)
    iempintro
  | cons p ps ih =>
    istart
    imod (ih (List.nodup_cons.1 hnd).2) with ⟨%idx, %cok, %rev, %reg, Hs⟩
    imod newServerNames_alloc (GF := GF) with ⟨%i₀, %c₀, %r₀, Hi₀, Hc₀, Hr₀⟩
    imod ghost_map_alloc_empty (GF := GF) (K := Loc) (V := MemStorNamesRec) with ⟨%g₀, Hg₀⟩
    imodintro
    obtain ⟨hp, hnd'⟩ := List.nodup_cons.1 hnd
    iexists (fun id => if id = p then i₀ else idx id), (fun id => if id = p then c₀ else cok id),
      (fun id => if id = p then r₀ else rev id), (fun id => if id = p then g₀ else reg id)
    iapply BigSepL.bigSepL_cons.2
    simp only [ite_true]
    iframe Hi₀ Hc₀ Hr₀ Hg₀
    iapply (BigSepL.bigSepL_mono (fun {k x} hk => by
      have hx : x ≠ p := fun e => hp (e ▸ List.mem_of_getElem? hk)
      simp only [if_neg hx]; exact BI.entails_refl)) $$ Hs

end allocG1

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]


/-- **The claimers' facts of a list of members** (probe C1): at a member's prefix, its store's. -/
def ΦsOf (ps : List w64) (idx : w64 → srvApi.KVSNames) : w64 → w64 → List w8 → GName → IProp GF :=
  fun p => srvFloorFacts ((idx ((ps.find? (fun id => decide (idPfxOf (W16 (uint.Z id)) = p))).getD 0)).slog)

/-- **The key registrations of a list of members**: at a member's prefix, its store's index. -/
def xsOf (ps : List w64) (idx : w64 → srvApi.KVSNames) : w64 → GName :=
  fun p => (idx ((ps.find? (fun id => decide (idPfxOf (W16 (uint.Z id)) = p))).getD 0)).slog

theorem find_pfx (ps : List w64) (hnd : (idPfxsOf ps).Nodup) (id : w64) (hid : id ∈ ps) :
    ps.find? (fun id' => decide (idPfxOf (W16 (uint.Z id')) = idPfxOf (W16 (uint.Z id)))) =
      some id := by
  induction ps with
  | nil => simp at hid
  | cons q ps ih =>
    simp only [idPfxsOf, List.map_cons, List.nodup_cons] at hnd
    rw [List.find?_cons]
    by_cases hq : q = id
    · subst hq; simp
    · have hid' : id ∈ ps := (List.mem_cons.1 hid).resolve_left (Ne.symm hq)
      have hne : idPfxOf (W16 (uint.Z q)) ≠ idPfxOf (W16 (uint.Z id)) := fun e =>
        hnd.1 (by rw [e]; exact List.mem_map_of_mem hid')
      simp only [hne, decide_false]
      exact ih hnd.2 hid'

theorem ΦsOf_at (ps : List w64) (idx : w64 → srvApi.KVSNames) (hnd : (idPfxsOf ps).Nodup)
    (id : w64) (hid : id ∈ ps) :
    ΦsOf (GF := GF) ps idx (idPfxOf (W16 (uint.Z id))) = srvFloorFacts (GF := GF) (idx id).slog := by
  unfold ΦsOf; rw [find_pfx ps hnd id hid]; rfl

theorem xsOf_at (ps : List w64) (idx : w64 → srvApi.KVSNames) (hnd : (idPfxsOf ps).Nodup)
    (id : w64) (hid : id ∈ ps) : xsOf ps idx (idPfxOf (W16 (uint.Z id))) = (idx id).slog := by
  unfold xsOf; rw [find_pfx ps hnd id hid]; rfl

/-- **What a member's ghost names agree on with the cluster's** (`allocN`'s per-member facts): its
server raft names the cluster's `γ` with its own registry, its KV names agreeing with the
cluster's KV names `γk`. -/
def memberGOk (γ : SrvRaft) (γk : KVNames) (g : MemberG GF) : Prop :=
  (∃ r, g.γ = { γ with reg := r }) ∧ g.ρ.rd.kv.st = γk.st ∧ g.ρ.rd.kv.c0 = γk.c0 ∧
    g.ρ.rd.kv.ch0 = γk.ch0 ∧ g.ρ.rd.kv.log0 = γk.log0 ∧ kvSame g.ρ.rd.kv γk ∧
    -- (FIT (A) step 2, #81) the workload pin's name the cluster's (`kvWlIs_congr`)
    g.ρ.rd.kv.wlg = γk.wlg

end alloc

section allocG
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The cluster's persistent facts a member's boot takes** (D7, `notes/etcd-dist-plan.md`: what the
deployment's start gives every member; `memberBoot_of`'s persistent arguments; heap-free): the server's raft
log invariant, the request ids' claims, the first claim's record, the proposals' mint, the read contexts
and the KV invariant, at the cluster's raft names `γ` and KV names `γk`, in the auth mode `on` (`kvInv`:
`kvInv` at `on = false`, `kvInv` from the auth state `srvAuthSt0` at `on = true`; #50 F7 S2). -/
def clusterFacts (γ : SrvRaft) (γk : KVNames) (issued cnt wn fs gen : GName) (on : Bool := false) :
    IProp GF :=
  iprop(srvRaftLogInv (⟨γ, [], W64 0⟩ : ServerRaftNames) ∗
    idClusterInv issued cnt wn fs gen srvFloorFacts ∗ (W64 0) ↪[issued]□ (none : Option IdClaimV) ∗
    srvPropMint ⟨γ, [], W64 0⟩ γk.ids ∗ srvRdCtxInv ⟨γ, [], W64 0⟩ issued ∗
    kvInv ⟨γ, [], W64 0⟩ γk ∗
    -- (FIT (A) step 2, #81) the cluster's KV workload pinned at no restriction (auth on: no pin)
    kvWlIsM on γk none ∗
    -- (#90 R2, design (d)) the cluster's KV names pinned at `γ.kvp` (`srvNet`'s renewal promise is stated there)
    srvKvPin γ γk)

instance clusterFacts_persistent (γ : SrvRaft) (γk : KVNames) (issued cnt wn fs gen : GName)
    (on : Bool) : Persistent (clusterFacts (GF := GF) γ γk issued cnt wn fs gen on) := by
  unfold clusterFacts; infer_instance

/-- The cluster's workload pin, out of its facts. -/
theorem clusterFacts_pin (γ : SrvRaft) (γk : KVNames) (issued cnt wn fs gen : GName) (on : Bool) :
    clusterFacts (GF := GF) γ γk issued cnt wn fs gen on ⊢ kvWlIsM on γk none := by
  iintro #H; iunfold clusterFacts at H; icases H with ⟨-, -, -, -, -, -, #Hp, -⟩; iexact Hp

/-- (#90 R2, design (d)) **The cluster's KV-names pin, out of its facts.** -/
theorem clusterFacts_kvPin (γ : SrvRaft) (γk : KVNames) (issued cnt wn fs gen : GName) (on : Bool) :
    clusterFacts (GF := GF) γ γk issued cnt wn fs gen on ⊢ srvKvPin γ γk := by
  iintro #H; iunfold clusterFacts at H; icases H with ⟨-, -, -, -, -, -, -, #Hp⟩; iexact Hp

/-- (#90 R2, design (d)) **A member's tie to the cluster's pin** (`srvKvTie`), from the cluster's facts and its KV
names' congruence to the cluster's (`memberBoot_of_sliceK`'s `kvCongr ρ.rd.kv γk`), at its raft names (the cluster's
but the storage registry, `memberGOk`): what the member's request path takes to move a forwarded renewal's promise
from the pinned names to its own (`validUntilUnderK_kvCongr`). -/
theorem clusterFacts_kvTie (γ : SrvRaft) (γk : KVNames) (issued cnt wn fs gen : GName) (on : Bool)
    (reg : GName) (γk' : KVNames) (h : kvCongr γk' γk) (hau : γk'.au = γk.au) :
    clusterFacts (GF := GF) γ γk issued cnt wn fs gen on ⊢ srvKvTie { γ with reg := reg } γk' := by
  iintro #H
  ihave #Hp := clusterFacts_kvPin γ γk issued cnt wn fs gen on $$ H
  iapply (srvKvTie_congr (γ := { γ with reg := reg }) h hau)
  iapply srvKvTie_of_pin
  -- the pin's name is not the storage registry's: `{ γ with reg := reg }.kvp = γ.kvp`
  have e : srvKvPin (GF := GF) { γ with reg := reg } γk = srvKvPin γ γk := rfl
  rw [e]
  iexact Hp

/-- **Member `id`'s slice of the cluster's allocation** (D7: what the deployment's start gives member
`id` alone; heap-free): its prefix's claims entry and key fact (at its store's index `x`), its node's
boot token but `proto.Marshal`'s contract (`nodeBootG`, at the bootstrap log `bl`), durable state and
vacancy, its snapshot directory, its wait slot, its store's fresh names `γs`, its certificate and
revisions' maps and its storage registry, all empty, and its prefix's names (`idPfxTok`). Its machine
adds `bootMarshal` and its prefix's facts' invariant (`memberBoot_of_slice`). -/
def memberSlice (γ : SrvRaft) (ps : List w64) (ctxs : List (List w8)) (bl : List EntryM)
    (cnt wn fs gen : GName) (x : GName) (γs : srvApi.KVSNames) (cok rev reg : GName) (id : w64) :
    IProp GF :=
  iprop(((idPfxOf (W16 (uint.Z id)), 0) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗
      idKeyFactAt fs (idPfxOf (W16 (uint.Z id)), 0) x ∗
      (nodeBootG γ.cl srvClusterN ps ctxs id bl ∗ raftState γ.cl id RaftState.init ∗
        nodeVacant γ.cl id) ∗
      ∃ γd : GName, ⌜γ.snapLoc id = some γd⌝ ∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit)) ∗
    idWaitTokAt wn (idPfxOf (W16 (uint.Z id)), 0) ∗
    (srvApi.newServerStoreFreshA (GF := GF) γs ∗ ghostMapAuth cok 1 (∅ : GMap w64 mvcc.Log) ∗
      ghostMapAuth rev 1 (∅ : GMap w64 Unit) ∗ ghostMapAuth reg 1 (∅ : GMap Loc MemStorNamesRec)) ∗
    idPfxTok gen (idPfxOf (W16 (uint.Z id))))

/-- **The cluster's part of the allocation, for a cluster of any size, over the global ghost state**
(D7, `notes/etcd-dist-plan.md`: what the deployment's start allocates once; no heap): each member's
store names, certificate and revisions' maps and storage registry (`newServerNames_allocL`), then the
cluster's resources (`srvClusterBoot_allocG`), returned as the cluster's facts, each member's slice
(over the members' ids `ids`, in their order) and the client's `etcdKV` (#90, step 3: in every lease mode). In the
auth mode `on` (#50 F7 S2; `on = true` only without a compactor, `Hon`): the alarm chain's auth bit is `on`,
the facts' KV invariant `kvInv`, and at `on = true` the client's `etcdKV` (at `kvModel`, in every lease
mode) comes with the auth history's view (`srvClusterBootOn_allocG`). -/
theorem clusterAllocNC (ids ps : List w64) (hperm : ps.Perm ids) (id0 : w64) (hid0 : id0 ∈ ids)
    (ctxs : List (List w8)) (boot : List LogEntry) (Hbc : BootCore ps ctxs boot)
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61)
    (lm : lease.Mode) (hap : lm = .revocable → leaseIdsApart ids)
    (cret : Nat := 0) (on : Bool := false)
    (Hon : on = true → cret = 0 := by exact fun h => nomatch h) (clk : GName := 0)
    -- (#90, the promise ghost's S3b) the KV names' lease timing names and constants (`KVNames.lt`), the caller's
    (lt : LeaseTimeNames := {})
    -- (#90 pg77 (d), pg79) the promotion extension of the KV names' constants not negative (`kvInv`'s last
    -- conjunct; the deployments' `D = 10^9`, `lease.minTTLCfg_of`)
    (hD : 0 ≤ lt.D := by decide)
    -- (#90 R2 (iv-b)) whether the members' peer addresses route `/leases` (`SrvRaft.lr`), the caller's
    -- (`srvClusterBoot_allocGW`'s, `srvClusterBootOn_allocG`'s)
    (lr : Bool := false) :
    ⊢ (⌜lm = .revocable⌝ -∗ leasetiming.clockTieXc clk) -∗ |={⊤}=> ∃ (γ : SrvRaft) (γk : KVNames) (issued cnt wn fs gen : GName)
        (idx : w64 → srvApi.KVSNames) (cok rev reg : w64 → GName),
      ⌜γk.clk = clk ∧ γ.lr = lr⌝ ∗ ⌜γk.lt.D = lt.D ∧ γk.lt.mt = lt.mt⌝ ∗
      ⌜γ.vs = ps ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧
        γ.boot = LogEntry.toEntries boot 0 ∧
        γk.c0 = W64 0 ∧ γk.ch0 = apply.alarmChain true false false ∧ γk.log0 = [[], []] ∧
        γk.ids.issued = issued ∧ γk.ids.wn = wn ∧ γk.ids.fs = fs ∧ γk.ids.gen = gen ∧
        γk.cret = cret ∧ γk.lm = lm ∧ kvPfxOk γk ∧ ¬ clusterNoSnap γ.cl ∧
        (∀ id ∈ ids, lm = .revocable → idPfxOf (W16 (uint.Z id)) ∈ γk.gps) ∧
        -- (no-mode N3 m5a) the deployment's auth setting `on`
        γk.au = on⌝ ∗
      clusterFacts (GF := GF) γ γk issued cnt wn fs gen on ∗
      ([∗list] id ∈ ids, memberSlice (GF := GF) γ ps ctxs (LogEntry.toEntries boot 0) cnt wn fs gen
        (xsOf ids idx (idPfxOf (W16 (uint.Z id)))) (idx id) (cok id) (rev id) (reg id) id) ∗
      -- (#90, the promise ghost's S6-b (1), pg11) each member's registration right as the claims' spender
      ([∗list] id ∈ ids, spRight γk id) ∗
      (if on then
        -- (F7 S13) with the KV names' raft log raft's (what the auth client's `RunAuth` needs)
        iprop(⌜γk.rlog = γ.log⌝ ∗
          etcdKV γk (kvStateOf (kvModel γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
          authHistView γk [srvAuthSt0])
      else etcdKV γk (kvModelSt γk (bootEntries (LogEntry.toEntries boot 0)))) := by
  obtain ⟨Hpnd, -, -⟩ := idPfxsOf_ok ps Hbc.lowNodup Hbc.lowNz
  have Hpsnd : ps.Nodup := by
    unfold idPfxsOf at Hpnd
    exact List.Pairwise.of_map _ (fun a b h e => h (by rw [e])) Hpnd
  have Hidnd : ids.Nodup := hperm.nodup_iff.1 Hpsnd
  have Hpsne : ps ≠ [] := fun h => by rw [h] at hperm; exact absurd (hperm.symm.subset hid0) (by simp)
  have Hnz : W64 0 ∉ ps := fun h => Hbc.lowNz _ h (by decide)
  cases on
  · istart
    iintro #Htie
    imod (newServerNames_allocL (GF := GF) ids Hidnd) with ⟨%idx, %cok, %rev, %reg, Hns⟩
    imod (srvClusterBoot_allocGW (GF := GF) ps ctxs boot (xsOf ids idx) (reg id0) Hrb Hrb2 Hbc Hpsnd
        Hpsne Hnz cret lm (idPfxOf (W16 (uint.Z id0))) (idPfxsOf ids)
        (gpsOk_of_apart lm ids id0 hid0 hap) false none clk lt hD lr) $$ Htie
      with ⟨%γ, %issued, %cnt, %wn, %fs, %gen, %γk, #Hpin, #Hkvp, %Hγ, %HnoSnap, #Hsrl, #Hkv, Hetcd, #Hcl, #H0, #Hpm,
        #Hrc, Hms, Hwns, Htoks, Hspr⟩
    obtain ⟨hvs, hrule, hboot, -, hc0, hch, hlog, hiss, -, hwn, hfs, hgen, hkr, hklg, hgp, hgps, hau, hclk, hlt, hlr⟩ := Hγ
    have HnoSnap : ¬ clusterNoSnap γ.cl := fun h => Bool.false_ne_true (HnoSnap.1 h)
    have hpo : kvPfxOk γk := kvPfxOk_of_apart γk ids id0 hid0 hgp hgps (fun h => hap (hklg ▸ h))
    ihave Hms := (BigSepL.bigSepL_perm hperm).1 $$ Hms
    ihave Hwns := (BigSepL.bigSepL_perm hperm).1 $$ Hwns
    ihave Htoks := (BigSepL.bigSepL_perm hperm).1 $$ Htoks
    ihave Hspr := (BigSepL.bigSepL_perm hperm).1 $$ Hspr
    imodintro
    iexists γ, γk, issued, cnt, wn, fs, gen, idx, cok, rev, reg
    isplitr
    · ipureintro; exact ⟨hclk, hlr⟩
    iframe %hlt
    isimp only [KVNames.lg, hklg, hboot] at Hetcd
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hetcd
    iframe Hspr
    isplitr
    · ipureintro
      exact ⟨hvs, hrule, hboot, hc0, hch, hlog, hiss, hwn, hfs, hgen, hkr, hklg, hpo, HnoSnap,
        fun id hid _ => by rw [hgps]; exact idPfxOf_mem_idPfxsOf _ id hid, hau⟩
    isplitr
    · iunfold clusterFacts
      rw [kvWlIsM_false]
      iframe #
    iunfold memberSlice
    iapply BigSepL.bigSepL_sep_eqv.2
    isplitl [Hms]
    · iexact Hms
    iapply BigSepL.bigSepL_sep_eqv.2
    isplitl [Hwns]
    · iexact Hwns
    iapply BigSepL.bigSepL_sep_eqv.2
    isplitl [Hns]
    · iexact Hns
    iexact Htoks

  · obtain rfl := Hon rfl
    istart
    iintro #Htie
    imod (newServerNames_allocL (GF := GF) ids Hidnd) with ⟨%idx, %cok, %rev, %reg, Hns⟩
    imod (srvClusterBootOn_allocG (GF := GF) ps ctxs boot (xsOf ids idx) (reg id0) Hrb Hrb2 Hbc Hpsnd
        Hpsne Hnz lm (idPfxOf (W16 (uint.Z id0))) (idPfxsOf ids)
        (gpsOk_of_apart lm ids id0 hid0 hap) (au := true) (hwlau := fun _ => rfl) (clk := clk) (lt := lt) (hD := hD) (lr := lr)) $$ Htie
      with ⟨%γ, %issued, %cnt, %wn, %fs, %gen, %γk, %Hγ, %HnoSnap, #Hsrl, #Hkv, #Hkvp, -, Hetcd, Hah, #Hcl, #H0, #Hpm,
        #Hrc, Hms, Hwns, Htoks, Hspr⟩
    obtain ⟨hvs, hrule, hboot, -, hc0, hch, hlog, hiss, -, hwn, hfs, hgen, hkr, hklg, hgp, hgps, hrl, hau, hclk, hlt, hlr⟩ := Hγ
    have HnoSnap : ¬ clusterNoSnap γ.cl := fun h => Bool.false_ne_true (HnoSnap.1 h)
    have hpo : kvPfxOk γk := kvPfxOk_of_apart γk ids id0 hid0 hgp hgps (fun h => hap (hklg ▸ h))
    ihave Hms := (BigSepL.bigSepL_perm hperm).1 $$ Hms
    ihave Hwns := (BigSepL.bigSepL_perm hperm).1 $$ Hwns
    ihave Htoks := (BigSepL.bigSepL_perm hperm).1 $$ Htoks
    ihave Hspr := (BigSepL.bigSepL_perm hperm).1 $$ Hspr
    imodintro
    iexists γ, γk, issued, cnt, wn, fs, gen, idx, cok, rev, reg
    isplitr
    · ipureintro; exact ⟨hclk, hlr⟩
    iframe %hlt
    isimp only [hboot, hau, Bool.true_eq_false, _root_.and_false, ↓reduceIte] at Hetcd
    rw [if_pos (rfl : true = true)]
    iframe Hetcd
    iframe Hah
    iframe %hrl
    iframe Hspr
    isplitr
    · ipureintro
      exact ⟨hvs, hrule, hboot, hc0, hch, hlog, hiss, hwn, hfs, hgen, hkr, hklg, hpo, HnoSnap,
        fun id hid _ => by rw [hgps]; exact idPfxOf_mem_idPfxsOf _ id hid, hau⟩
    isplitr
    · iunfold clusterFacts
      iframe #
      iunfold kvWlIsM; ipureintro; rfl
    iunfold memberSlice
    iapply BigSepL.bigSepL_sep_eqv.2
    isplitl [Hms]
    · iexact Hms
    iapply BigSepL.bigSepL_sep_eqv.2
    isplitl [Hwns]
    · iexact Hwns
    iapply BigSepL.bigSepL_sep_eqv.2
    isplitl [Hns]
    · iexact Hns
    iexact Htoks


/-- `clusterAllocNC` at the clock name `0` (the KV names' clock unallocated: no clock tie). -/
theorem clusterAllocN (ids ps : List w64) (hperm : ps.Perm ids) (id0 : w64) (hid0 : id0 ∈ ids)
    (ctxs : List (List w8)) (boot : List LogEntry) (Hbc : BootCore ps ctxs boot)
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61)
    (lm : lease.Mode) (hap : lm = .revocable → leaseIdsApart ids)
    (cret : Nat := 0) (on : Bool := false)
    (Hon : on = true → cret = 0 := by exact fun h => nomatch h) :
    ⊢ (⌜lm = .revocable⌝ -∗ leasetiming.clockTieXc 0) -∗ |={⊤}=> ∃ (γ : SrvRaft) (γk : KVNames) (issued cnt wn fs gen : GName)
        (idx : w64 → srvApi.KVSNames) (cok rev reg : w64 → GName),
      ⌜γ.vs = ps ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧
        γ.boot = LogEntry.toEntries boot 0 ∧
        γk.c0 = W64 0 ∧ γk.ch0 = apply.alarmChain true false false ∧ γk.log0 = [[], []] ∧
        γk.ids.issued = issued ∧ γk.ids.wn = wn ∧ γk.ids.fs = fs ∧ γk.ids.gen = gen ∧
        γk.cret = cret ∧ γk.lm = lm ∧ kvPfxOk γk ∧ ¬ clusterNoSnap γ.cl ∧
        (∀ id ∈ ids, lm = .revocable → idPfxOf (W16 (uint.Z id)) ∈ γk.gps) ∧
        -- (no-mode N3 m5a) the deployment's auth setting `on`
        γk.au = on⌝ ∗
      clusterFacts (GF := GF) γ γk issued cnt wn fs gen on ∗
      ([∗list] id ∈ ids, memberSlice (GF := GF) γ ps ctxs (LogEntry.toEntries boot 0) cnt wn fs gen
        (xsOf ids idx (idPfxOf (W16 (uint.Z id)))) (idx id) (cok id) (rev id) (reg id) id) ∗
      (if on then
        -- (F7 S13) with the KV names' raft log raft's (what the auth client's `RunAuth` needs)
        iprop(⌜γk.rlog = γ.log⌝ ∗
          etcdKV γk (kvStateOf (kvModel γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
          authHistView γk [srvAuthSt0])
      else etcdKV γk (kvModelSt γk (bootEntries (LogEntry.toEntries boot 0)))) := by
  istart
  iintro #Htie
  imod (clusterAllocNC (GF := GF) ids ps hperm id0 hid0 ctxs boot Hbc Hrb Hrb2 lm hap cret on Hon 0) $$ Htie
    with ⟨%γ, %γk, %issued, %cnt, %wn, %fs, %gen, %idx, %cok, %rev, %reg, -, -, Hp, Hf, Hsl, -, He⟩
  imodintro
  iexists γ, γk, issued, cnt, wn, fs, gen, idx, cok, rev, reg
  iframe Hp
  iframe Hf
  iframe Hsl
  iexact He

end allocG

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **Member `id`'s slice at any incarnation key** (B4 S3, `notes/etcd-crash-b4.md` §3.1): `memberSlice` at the
key `(pfx, n)` of its prefix `pfx` (a first start's `n = 0`; a first start after crashes of earlier first starts, a
fresh key `idIncarnation_alloc` gave), and its prefix's names or its prefix's facts' invariant (`idPfxInv`, once an
earlier generation allocated it from the token). -/
def memberSliceK (γ : SrvRaft) (ps : List w64) (ctxs : List (List w8)) (bl : List EntryM)
    (cnt wn fs gen : GName) (n : Nat) (x : GName) (γs : srvApi.KVSNames) (cok rev reg : GName) (id : w64) :
    IProp GF :=
  iprop(((idPfxOf (W16 (uint.Z id)), n) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗
      idKeyFactAt fs (idPfxOf (W16 (uint.Z id)), n) x ∗
      (nodeBootG γ.cl srvClusterN ps ctxs id bl ∗ raftState γ.cl id RaftState.init ∗
        nodeVacant γ.cl id) ∗
      ∃ γd : GName, ⌜γ.snapLoc id = some γd⌝ ∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit)) ∗
    idWaitTokAt wn (idPfxOf (W16 (uint.Z id)), n) ∗
    (srvApi.newServerStoreFreshA (GF := GF) γs ∗ ghostMapAuth cok 1 (∅ : GMap w64 mvcc.Log) ∗
      ghostMapAuth rev 1 (∅ : GMap w64 Unit) ∗ ghostMapAuth reg 1 (∅ : GMap Loc MemStorNamesRec)) ∗
    (idPfxTok gen (idPfxOf (W16 (uint.Z id))) ∨ idPfxInv gen (idPfxOf (W16 (uint.Z id)))))

omit v3rpc_sem in
/-- `memberSlice` is `memberSliceK` at the first key, with the prefix's token. -/
theorem memberSlice_K (γ : SrvRaft) (ps : List w64) (ctxs : List (List w8)) (bl : List EntryM)
    (cnt wn fs gen : GName) (x : GName) (γs : srvApi.KVSNames) (cok rev reg : GName) (id : w64) :
    memberSlice (GF := GF) γ ps ctxs bl cnt wn fs gen x γs cok rev reg id ⊢
      memberSliceK γ ps ctxs bl cnt wn fs gen 0 x γs cok rev reg id := by
  unfold memberSlice memberSliceK
  iintro ⟨Ha, Hw, Hs, Ht⟩
  iframe Ha Hw Hs
  ileft; iexact Ht

/-- **A prefix's facts' invariant, from its names or itself** (B4 S3: `memberSliceK`'s prefix row). -/
theorem idPfxInv_of_tokOrInv (gen : GName) (p : w64) (E : CoPset) :
    ⊢ idPfxTok (GF := GF) gen p ∨ idPfxInv gen p ={E}=∗ idPfxInv gen p := by
  iintro (Ht | #Hpi)
  · iapply (idPfxInv_alloc gen p E) $$ Ht
  · imodintro; iexact Hpi

/-- **A member's `memberBoot` from the cluster's facts and its slice** (D7: a member's boot, on its own
machine; `memberBoot_of` over `clusterFacts` and `memberSlice`): with `proto.Marshal`'s contract at its
heap (`nodeBoot_of_G`), its prefix's facts' invariant allocated here (`idPfxInv_alloc`). At any mask `E`
(P4-20): it only allocates. -/
theorem memberBoot_of_sliceK (γ : SrvRaft) (ps : List w64) (ctxs : List (List w8)) (bl : List EntryM)
    (reg : GName) (issued cnt wn fs gen : GName) (γk : KVNames)
    (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (id : w64) (γm : mvcc.api.MvccName) (γs : srvApi.KVSNames) (cok rev : GName) (x : GName)
    (Hx : x = γs.slog)
    (Hiss : γk.ids.issued = issued) (Hwn : γk.ids.wn = wn) (Hfs : γk.ids.fs = fs)
    (Hgen : γk.ids.gen = gen) (Hc0 : γk.c0 = W64 0)
    (Hch : γk.ch0 = apply.alarmChain true false false) (Hlog : γk.log0 = [[], []]) (Hau : γk.au = false)
    (Hvs : γ.vs = ps)
    (lm : lease.Mode) (hrun : lease.runCfg (GF := GF) lm lm)
    (Hklg : γk.lm = lm) (hpfx : lm = .revocable → idPfxOf (W16 (uint.Z id)) ∈ γk.gps)
    (hpo : kvPfxOk γk)
    (HΦ : Φs (idPfxOf (W16 (uint.Z id))) = srvFloorFacts (GF := GF) γs.slog)
    (Hns : ¬ clusterNoSnap γ.cl) (n : Nat)
    -- (#90 pg3) the cluster's lease timing constants `lt`'s
    (lt : LeaseTimeNames) (Hlt : kvLtOk γk lt) (E : CoPset := ⊤) :
    ⊢ bootMarshal ps ctxs bl -∗ clusterFacts γ γk issued cnt wn fs gen -∗
      memberSliceK γ ps ctxs bl cnt wn fs gen n x γs cok rev reg id -∗
      -- (#90 pg13, S6-b (1)) in the revocable mode its registration right as the claims' spender
      (⌜lm = .revocable⌝ -∗ spRight γk id) ={E}=∗
      ∃ ρ : ReqNames, ⌜ρ.rd.kv.st = γk.st ∧ ρ.rd.kv.c0 = γk.c0 ∧ ρ.rd.kv.ch0 = γk.ch0 ∧
        ρ.rd.kv.log0 = γk.log0 ∧ kvSame ρ.rd.kv γk ∧ kvCongr ρ.rd.kv γk ∧ ρ.ids.gen = γk.ids.gen⌝ ∗
        memberBoot { γ with reg := reg } ctxs ρ (env₀ γm γs rev (srvApi.kvNx ρ.rd)) Φs id
          lm lt := by
  letI := srvAnyStor (GF := GF)
  rw [clusterFacts]
  iintro #Hm #Hf Hs Hsp
  icases Hf with ⟨#Hsrl, #Hcl, #H0, #Hpm, #Hrc, #Hkv, -, #Hkvp⟩
  iunfold memberSliceK at Hs
  icases Hs with ⟨⟨Hp, Hkf, ⟨Hnb, Hrs⟩, Hsd⟩, Hw, ⟨Hi, Hc, Hr, Hg⟩, Ht⟩
  imod (idPfxInv_of_tokOrInv gen (idPfxOf (W16 (uint.Z id))) E) $$ Ht with #Hpi
  ihave Hnb' : nodeBoot γ.cl srvClusterN ps ctxs id $$ [Hnb]
  · iapply (nodeBoot_of_G γ.cl srvClusterN ps ctxs id bl)
    iframe Hnb Hm
  iapply (memberBoot_ofK γ ps ctxs reg issued cnt wn fs gen γk Φs id γm γs cok rev x Hx Hiss Hwn Hfs Hgen
    Hc0 Hch Hlog Hau Hvs lm hrun Hklg hpfx hpo HΦ Hns n lt Hlt) $$ Hsrl Hcl H0 Hpm Hrc Hkv Hkvp [Hp Hkf Hnb' Hrs Hsd]
    Hw Hg Hi Hc Hr Hpi Hsp
  iframe Hp Hkf Hnb' Hrs Hsd

/-- **A member's `memberBoot` from its first slice** (`memberBoot_of_sliceK` at the first key). -/
theorem memberBoot_of_slice (γ : SrvRaft) (ps : List w64) (ctxs : List (List w8)) (bl : List EntryM)
    (reg : GName) (issued cnt wn fs gen : GName) (γk : KVNames)
    (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (id : w64) (γm : mvcc.api.MvccName) (γs : srvApi.KVSNames) (cok rev : GName) (x : GName)
    (Hx : x = γs.slog)
    (Hiss : γk.ids.issued = issued) (Hwn : γk.ids.wn = wn) (Hfs : γk.ids.fs = fs)
    (Hgen : γk.ids.gen = gen) (Hc0 : γk.c0 = W64 0)
    (Hch : γk.ch0 = apply.alarmChain true false false) (Hlog : γk.log0 = [[], []]) (Hau : γk.au = false)
    (Hvs : γ.vs = ps)
    (lm : lease.Mode) (hrun : lease.runCfg (GF := GF) lm lm)
    (Hklg : γk.lm = lm) (hpfx : lm = .revocable → idPfxOf (W16 (uint.Z id)) ∈ γk.gps)
    (hpo : kvPfxOk γk)
    (HΦ : Φs (idPfxOf (W16 (uint.Z id))) = srvFloorFacts (GF := GF) γs.slog)
    (Hns : ¬ clusterNoSnap γ.cl)
    -- (#90 pg3) the cluster's lease timing constants `lt`'s
    (lt : LeaseTimeNames) (Hlt : kvLtOk γk lt) (E : CoPset := ⊤) :
    ⊢ bootMarshal ps ctxs bl -∗ clusterFacts γ γk issued cnt wn fs gen -∗
      memberSlice γ ps ctxs bl cnt wn fs gen x γs cok rev reg id -∗
      -- (#90 pg13, S6-b (1)) in the revocable mode its registration right as the claims' spender
      (⌜lm = .revocable⌝ -∗ spRight γk id) ={E}=∗
      ∃ ρ : ReqNames, ⌜ρ.rd.kv.st = γk.st ∧ ρ.rd.kv.c0 = γk.c0 ∧ ρ.rd.kv.ch0 = γk.ch0 ∧
        ρ.rd.kv.log0 = γk.log0 ∧ kvSame ρ.rd.kv γk ∧ kvCongr ρ.rd.kv γk⌝ ∗
        memberBoot { γ with reg := reg } ctxs ρ (env₀ γm γs rev (srvApi.kvNx ρ.rd)) Φs id
          lm lt := by
  iintro #Hm #Hf Hs Hsp
  ihave Hs := memberSlice_K $$ Hs
  imod (memberBoot_of_sliceK γ ps ctxs bl reg issued cnt wn fs gen γk Φs id γm γs cok rev x Hx Hiss Hwn Hfs Hgen
    Hc0 Hch Hlog Hau Hvs lm hrun Hklg hpfx hpo HΦ Hns 0 lt Hlt E) $$ Hm Hf Hs Hsp with ⟨%ρ, %Hρ, Hmb⟩
  imodintro
  iexists ρ
  iframe Hmb
  ipureintro
  exact ⟨Hρ.1, Hρ.2.1, Hρ.2.2.1, Hρ.2.2.2.1, Hρ.2.2.2.2.1, Hρ.2.2.2.2.2.1⟩

/-- A member's raft names are its boot names' (`memberBoot`'s first fact), kept with the boot (#90 R2: the
`Serve_dist` callers read `ρ.rd.raft.raft.lr` off it). -/
theorem memberBoot_raftEq (γ : SrvRaft) (ctxs : List (List w8)) (ρ : ReqNames) (E₀ : apply.AEnv GF)
    (Φs : w64 → w64 → List w8 → GName → IProp GF) (id : w64) (m : lease.Mode) (lt : LeaseTimeNames) :
    memberBoot γ ctxs ρ E₀ Φs id m lt ⊢
      ⌜ρ.rd.raft.raft = γ⌝ ∗ memberBoot γ ctxs ρ E₀ Φs id m lt := by
  unfold memberBoot
  iintro ⟨%h, H⟩
  isplitr
  · ipureintro; rw [h.1]
  iframe H
  ipureintro; exact h

/-- **A member's `memberBootOn` from the cluster's facts and its slice, auth on** (F7 S2, 2026-11-26;
`memberBoot_of_slice`'s, over `memberBootOn_ofMC`): the facts at `on = true` (`kvInv`),
and in the revocable mode no lease expiring (`lease.bootCfg`'s auth row). -/
theorem memberBootOn_of_slice (γ : SrvRaft) (ps : List w64) (ctxs : List (List w8)) (bl : List EntryM)
    (reg : GName) (issued cnt wn fs gen : GName) (γk : KVNames)
    (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (id : w64) (γm : mvcc.api.MvccName) (γs : srvApi.KVSNames) (cok rev : GName) (x : GName)
    (Hx : x = γs.slog)
    (Hiss : γk.ids.issued = issued) (Hwn : γk.ids.wn = wn) (Hfs : γk.ids.fs = fs)
    (Hgen : γk.ids.gen = gen) (Hc0 : γk.c0 = W64 0)
    (Hch : γk.ch0 = apply.alarmChain true false false) (Hlog : γk.log0 = [[], []])
    (Hvs : γ.vs = ps)
    (lm : lease.Mode) (hrun : lease.runCfg (GF := GF) lm lm)
    (hne : lm = .revocable → lease.leasesNoExpiry) (Hklg : γk.lm = lm)
    (hpfx : lm = .revocable → idPfxOf (W16 (uint.Z id)) ∈ γk.gps) (hpo : kvPfxOk γk)
    (HΦ : Φs (idPfxOf (W16 (uint.Z id))) = srvFloorFacts (GF := GF) γs.slog)
    (Hau : γk.au = true)
    -- (#90 pg3) the cluster's lease timing constants `lt`'s
    (lt : LeaseTimeNames) (Hlt : kvLtOk γk lt) :
    ⊢ bootMarshal ps ctxs bl -∗ clusterFacts γ γk issued cnt wn fs gen true -∗
      memberSlice γ ps ctxs bl cnt wn fs gen x γs cok rev reg id -∗
      -- (#90 pg13, S6-b (1)) in the revocable mode its registration right as the claims' spender
      (⌜lm = .revocable⌝ -∗ spRight γk id) ={⊤}=∗
      ∃ ρ : ReqNames, ⌜ρ.rd.kv.st = γk.st ∧ ρ.rd.kv.c0 = γk.c0 ∧ ρ.rd.kv.ch0 = γk.ch0 ∧
        ρ.rd.kv.log0 = γk.log0 ∧ ρ.rd.kv.hist = γk.hist ∧
        ρ.rd.raft = ⟨{ γ with reg := reg }, [], W64 0⟩ ∧ kvSame ρ.rd.kv γk ∧ kvCongr ρ.rd.kv γk⌝ ∗
        memberBootOn { γ with reg := reg } ctxs ρ (env₀ γm γs rev (srvApi.kvNx ρ.rd)) Φs id
          lm lt := by
  letI := srvAnyStor (GF := GF)
  rw [clusterFacts]
  iintro #Hm #Hf Hs Hsp
  icases Hf with ⟨#Hsrl, #Hcl, #H0, #Hpm, #Hrc, #Hkv, -, #Hkvp⟩
  iunfold memberSlice at Hs
  icases Hs with ⟨⟨Hp, Hkf, ⟨Hnb, Hrs⟩, Hsd⟩, Hw, ⟨Hi, Hc, Hr, Hg⟩, Ht⟩
  imod (idPfxInv_alloc gen (idPfxOf (W16 (uint.Z id))) ⊤) $$ Ht with #Hpi
  ihave Hnb' : nodeBoot γ.cl srvClusterN ps ctxs id $$ [Hnb]
  · iapply (nodeBoot_of_G γ.cl srvClusterN ps ctxs id bl)
    iframe Hnb Hm
  iapply (memberBootOn_ofMC γ ps ctxs reg issued cnt wn fs gen γk Φs id γm γs cok rev x Hx Hiss Hwn Hfs
    Hgen Hc0 Hch Hlog Hvs lm hrun hne Hklg hpfx hpo HΦ Hau lt Hlt) $$ Hsrl Hcl H0 Hpm Hrc Hkv Hkvp
    [Hp Hkf Hnb' Hrs Hsd] Hw Hg Hi Hc Hr Hpi Hsp
  iframe Hp Hkf Hnb' Hrs Hsd

/-- **Every member's `memberBoot`, from the cluster's facts and the members' slices** (probe C2, its
ghost names chosen; D7: `memberBoot_of_slice` folded over any list `L` of the members' ids, what a single
process does for all its members). -/
theorem memberBoots_of (γ : SrvRaft) (ps : List w64) (ctxs : List (List w8)) (bl : List EntryM)
    (issued cnt wn fs gen : GName) (γk : KVNames) (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (γm : mvcc.api.MvccName) (idx : w64 → srvApi.KVSNames) (cok rev reg : w64 → GName)
    (xs : w64 → GName)
    (Hiss : γk.ids.issued = issued) (Hwn : γk.ids.wn = wn) (Hfs : γk.ids.fs = fs)
    (Hgen : γk.ids.gen = gen) (Hc0 : γk.c0 = W64 0)
    (Hch : γk.ch0 = apply.alarmChain true false false) (Hlog : γk.log0 = [[], []]) (Hau : γk.au = false)
    (Hvs : γ.vs = ps)
    (lm : lease.Mode) (hrun : lease.runCfg (GF := GF) lm lm)
    (Hklg : γk.lm = lm) (hpo : kvPfxOk γk)
    -- (auth-lease S4, 2026-11-16) the cluster outside raft's no-snapshot mode
    (Hnsn : ¬ clusterNoSnap γ.cl) (L : List w64)
    (hpfx : ∀ id ∈ L, lm = .revocable → idPfxOf (W16 (uint.Z id)) ∈ γk.gps)
    (HΦ : ∀ id ∈ L, Φs (idPfxOf (W16 (uint.Z id))) = srvFloorFacts (GF := GF) (idx id).slog)
    (Hx : ∀ id ∈ L, xs (idPfxOf (W16 (uint.Z id))) = (idx id).slog)
    -- (#90 pg3) the cluster's lease timing constants `lt`'s
    (lt : LeaseTimeNames) (Hlt : kvLtOk γk lt) :
    ⊢ bootMarshal ps ctxs bl -∗ clusterFacts γ γk issued cnt wn fs gen -∗
      ([∗list] id ∈ L, memberSlice γ ps ctxs bl cnt wn fs gen (xs (idPfxOf (W16 (uint.Z id)))) (idx id)
        (cok id) (rev id) (reg id) id) -∗
      -- (#90 pg13, S6-b (1)) each member's registration right as the claims' spender
      ([∗list] id ∈ L, spRight γk id) ={⊤}=∗
      ∃ gs : List (MemberG GF), ⌜gs.map (·.id) = L ∧ ∀ g ∈ gs, memberGOk γ γk g⌝ ∗
        [∗list] g ∈ gs, memberBoot g.γ ctxs g.ρ g.E Φs g.id lm lt := by
  induction L with
  | nil =>
    iintro #_ #_ _ _
    imodintro
    iexists []
    isplitr
    · ipureintro; exact ⟨rfl, fun g h => by simp at h⟩
    iempintro
  | cons q L ih =>
    iintro #Hm #Hf Hss Hsps
    ihave Hss := BigSepL.bigSepL_cons.1 $$ Hss
    icases Hss with ⟨Hs, Hss⟩
    ihave Hsps := BigSepL.bigSepL_cons.1 $$ Hsps
    icases Hsps with ⟨Hsp, Hsps⟩
    ihave Hsp := spWand_intro q (lm = .revocable) $$ Hsp
    imod (memberBoot_of_slice γ ps ctxs bl (reg q) issued cnt wn fs gen γk Φs q γm (idx q) (cok q) (rev q)
        (xs (idPfxOf (W16 (uint.Z q)))) (Hx q (by simp)) Hiss Hwn Hfs Hgen Hc0 Hch Hlog Hau Hvs lm
        hrun Hklg (hpfx q (by simp)) hpo (HΦ q (by simp)) Hnsn lt Hlt) $$ Hm Hf Hs Hsp with ⟨%ρ, %Hρ, Hb⟩
    imod (ih (fun id h => hpfx id (List.mem_cons_of_mem _ h)) (fun id h => HΦ id (List.mem_cons_of_mem _ h))
        (fun id h => Hx id (List.mem_cons_of_mem _ h))) $$ Hm Hf Hss Hsps with ⟨%gs, %Hgs, Hbs⟩
    imodintro
    iexists ⟨q, { γ with reg := reg q }, ρ, env₀ γm (idx q) (rev q) (srvApi.kvNx ρ.rd)⟩ :: gs
    isplitr
    · ipureintro
      refine ⟨by simp [Hgs.1], fun g hg => ?_⟩
      rcases List.mem_cons.1 hg with rfl | hg
      · exact ⟨⟨reg q, rfl⟩, Hρ.1, Hρ.2.1, Hρ.2.2.1, Hρ.2.2.2.1, Hρ.2.2.2.2.1, Hρ.2.2.2.2.2.wlg⟩
      · exact Hgs.2 g hg
    iapply BigSepL.bigSepL_cons.2
    iframe

/-- **A start bundle with a peer address, split at its HTTP protocol**: the peer address's listen right and
unregistered protocol, and the fresh bundle at any network once the address is reserved for HTTP
(`http.httpAddrFree`, 2026-11-24) with the network's raft protocol. -/
theorem memberStartRes_split (n p : GoString) (c : Option GoString) :
    memberStartRes (GF := GF) n ⟨some p, c⟩ ⊢
      (netAddrFree p ∗ http.proxyOk p) ∗ (∀ γn : NetNames GF,
        (http.httpAddrFree p ∗ http.httpProtoAtG p (raftProto (netRh γn))) -∗
          peerAddrsOk γn -∗ memberFreshRes n ⟨some p, c⟩ γn) := by
  simp only [memberStartRes, memberFreshRes]
  iintro ⟨#Hv, WaHw, Hf, Hc⟩
  iframe Hf
  iintro %γn Ho #Hpao
  iframe; iframe #

/-- **What `Main` takes of the ghost state, for a cluster of any size** (see the file header):
`alloc3` for the members `ms` (each its name, its peer address and its optional client address),
whose ids are `ids` in the members' order, `id0` one of them. -/
theorem allocNW (hne : mvcc.api.names_nonempty.law) (ids ps : List w64) (hperm : ps.Perm ids)
    (id0 : w64) (hid0 : id0 ∈ ids)
    (ctxs : List (List w8)) (boot : List LogEntry) (Hbc : BootCore ps ctxs boot)
    (dir : w64 → List GoString) (ms : List (GoString × GoString × Option GoString))
    (Hd0 : dir 0 = [])
    (Hhost : ∀ (i : w64) (h : GoString), go!"http://" ++ h ∈ dir i → h ∈ ms.map (·.2.1))
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61)
    (lm : lease.Mode) (hrun : lease.runCfg (GF := GF) lm lm)
    (hap : lm = .revocable → leaseIdsApart ids)
    (cret : Nat := 0)
    -- (#90 pg25, S7a) the KV names' clock name, the caller's (its guarded mirror the premise)
    (clk : GName := 0) :
    ⊢ (⌜lm = .revocable⌝ -∗ leasetiming.clockTieXc clk) -∗ bootMarshal (GF := GF) ps ctxs (LogEntry.toEntries boot 0) -∗
      ([∗list] m ∈ ms, memberStartRes (GF := GF) m.1 ⟨some m.2.1, m.2.2⟩) ={⊤}=∗
      ∃ (γ : SrvRaft) (γk : KVNames) (Φs : w64 → w64 → List w8 → GName → IProp GF)
        (γn : NetNames GF) (gs : List (MemberG GF)),
      -- (FIT (A) step 2, #81) the cluster's KV workload pinned at no restriction
      kvWlIs γk none ∗
      ⌜γ.vs = ps ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧
        γ.boot = LogEntry.toEntries boot 0 ∧ γn.N = srvNet γ ∧ γn.dir = dir ∧
        gs.map (·.id) = ids ∧ (∀ g ∈ gs, memberGOk γ γk g) ∧
        γk.c0 = W64 0 ∧ γk.ch0 = apply.alarmChain true false false ∧ γk.log0 = [[], []] ∧
        γk.cret = cret ∧ γ.lr = false⌝ ∗
      (□ ∀ lid : w64, netHttpOk γn lid) ∗
      ([∗list] g ∈ gs, memberBoot g.γ ctxs g.ρ g.E Φs g.id lm) ∗
      ([∗list] m ∈ ms, memberFreshRes m.1 ⟨some m.2.1, m.2.2⟩ γn) ∗
      etcdKV γk (kvModelSt γk (bootEntries (LogEntry.toEntries boot 0))) := by
  obtain ⟨Hpnd, -, -⟩ := idPfxsOf_ok ps Hbc.lowNodup Hbc.lowNz
  have Hipnd : (idPfxsOf ids).Nodup := (hperm.map _).nodup_iff.1 Hpnd
  iintro #Htie #Hmarsh Hss
  -- each start bundle's HTTP protocol, apart
  ihave Hss := BigSepL.bigSepL_mono (fun {k m} _ => memberStartRes_split (GF := GF) m.1 m.2.1 m.2.2) $$ Hss
  ihave Hss := BigSepL.bigSepL_sep_eqv.1 $$ Hss
  icases Hss with ⟨Hfs, Hws⟩
  have γm : mvcc.api.MvccName := Classical.choice hne.1
  -- (D7) the cluster's part, then each member's
  imod (clusterAllocNC (GF := GF) ids ps hperm id0 hid0 ctxs boot Hbc Hrb Hrb2 lm hap cret false
      (fun h => nomatch h) clk) $$ Htie
    with ⟨%γ, %γk, %issued, %cnt, %wn, %fs, %gen, %idx, %cok, %rev, %reg, %Hclr, %hlt, %Hγ, #Hf, Hsl, Hspr, Hetcd⟩
  ihave #Hpin := clusterFacts_pin γ γk issued cnt wn fs gen false $$ Hf
  obtain ⟨hvs, hrule, hboot, hc0, hch, hlog, hiss, hwn, hfs, hgen, hkr, hklg, hpo, HnoSnap, hgps, hau⟩ := Hγ
  isimp only [Bool.false_eq_true, ↓reduceIte] at Hetcd
  imod (memberBoots_of γ ps ctxs (LogEntry.toEntries boot 0) issued cnt wn fs gen γk (ΦsOf ids idx) γm idx
      cok rev reg (xsOf ids idx) hiss hwn hfs hgen hc0 hch hlog hau hvs lm hrun hklg hpo HnoSnap ids hgps
      (fun id hid => ΦsOf_at ids idx Hipnd id hid) (fun id hid => xsOf_at ids idx Hipnd id hid) _
      (kvLtOk_of_eq hlt))
    $$ Hmarsh Hf Hsl Hspr with ⟨%gs, %Hgs, Hbs⟩
  -- the raft network, each peer address reserved for the raft protocol
  imod (netNames_alloc (srvNet γ) dir (∅ : GMap w64 Unit) ⊤) with ⟨%γn, %Hγn, -, #Hreg, #Hrnw0⟩
  ihave #Hrnw := leasehttp.renewRegInv_of_inv γn.rnw $$ Hrnw0
  have Hd0' : γn.dir 0 = [] := by rw [Hγn.2]; exact Hd0
  ihave Hfs : [∗list] a ∈ ms.map (·.2.1), netAddrFree (GF := GF) a ∗ http.proxyOk (GF := GF) a $$ [Hfs]
  · rw [BigSepL.bigSepL_map]; iexact Hfs
  imod (netHttp_reserveLP γn (ms.map (·.2.1)) Hd0' (fun i h hm => Hhost i h (by rw [← Hγn.2]; exact hm)))
    $$ Hreg Hrnw Hfs with ⟨#Hnet, #Hpao, Hos⟩
  rw [BigSepL.bigSepL_map] at *
  ihave Hfr := BigSepL.bigSepL_wand $$ Hos [Hws]
  · iapply BigSepL.bigSepL_mono (fun {k m} _ => forall_elim γn) $$ Hws
  -- (lease 7(b) Phase B) each fresh bundle with the network's peer URLs' protocol
  ihave Hfr : [∗list] m ∈ ms, memberFreshRes (GF := GF) m.1 ⟨some m.2.1, m.2.2⟩ γn $$ [Hfr]
  · iapply BigSepL.bigSepL_impl $$ Hfr
    iintro !> %k %x %_ Hw
    iapply Hw
    iexact Hpao
  imodintro
  iexists γ, γk, ΦsOf ids idx, γn, gs
  iframe Hbs Hfr Hetcd
  isplitr
  · rw [← kvWlIsM_false]; iexact Hpin
  isplitr
  · ipureintro
    exact ⟨hvs, hrule, hboot, Hγn.1, Hγn.2, Hgs.1, Hgs.2, hc0, hch, hlog, hkr, Hclr.2⟩
  iexact Hnet

/-- `allocNW` without the workload pin. -/
theorem allocN (hne : mvcc.api.names_nonempty.law) (ids ps : List w64) (hperm : ps.Perm ids)
    (id0 : w64) (hid0 : id0 ∈ ids)
    (ctxs : List (List w8)) (boot : List LogEntry) (Hbc : BootCore ps ctxs boot)
    (dir : w64 → List GoString) (ms : List (GoString × GoString × Option GoString))
    (Hd0 : dir 0 = [])
    (Hhost : ∀ (i : w64) (h : GoString), go!"http://" ++ h ∈ dir i → h ∈ ms.map (·.2.1))
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61)
    (lm : lease.Mode) (hrun : lease.runCfg (GF := GF) lm lm)
    (hap : lm = .revocable → leaseIdsApart ids)
    (cret : Nat := 0)
    -- (#90 pg25, S7a) the KV names' clock name, the caller's (its guarded mirror the premise)
    (clk : GName := 0) :
    ⊢ (⌜lm = .revocable⌝ -∗ leasetiming.clockTieXc clk) -∗ bootMarshal (GF := GF) ps ctxs (LogEntry.toEntries boot 0) -∗
      ([∗list] m ∈ ms, memberStartRes (GF := GF) m.1 ⟨some m.2.1, m.2.2⟩) ={⊤}=∗
      ∃ (γ : SrvRaft) (γk : KVNames) (Φs : w64 → w64 → List w8 → GName → IProp GF)
        (γn : NetNames GF) (gs : List (MemberG GF)),
      ⌜γ.vs = ps ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧
        γ.boot = LogEntry.toEntries boot 0 ∧ γn.N = srvNet γ ∧ γn.dir = dir ∧
        gs.map (·.id) = ids ∧ (∀ g ∈ gs, memberGOk γ γk g) ∧
        γk.c0 = W64 0 ∧ γk.ch0 = apply.alarmChain true false false ∧ γk.log0 = [[], []] ∧
        γk.cret = cret ∧ γ.lr = false⌝ ∗
      (□ ∀ lid : w64, netHttpOk γn lid) ∗
      ([∗list] g ∈ gs, memberBoot g.γ ctxs g.ρ g.E Φs g.id lm) ∗
      ([∗list] m ∈ ms, memberFreshRes m.1 ⟨some m.2.1, m.2.2⟩ γn) ∗
      etcdKV γk (kvModelSt γk (bootEntries (LogEntry.toEntries boot 0))) := by
  iintro #Htie #Hmarsh Hss
  imod (allocNW hne ids ps hperm id0 hid0 ctxs boot Hbc dir ms Hd0 Hhost Hrb Hrb2 lm hrun hap cret clk)
    $$ Htie Hmarsh Hss with ⟨%γ, %γk, %Φs, %γn, %gs, -, H⟩
  imodintro
  iexists γ, γk, Φs, γn, gs
  iexact H

end alloc

end etcdstart
end EtcdGrove
end Perennial
